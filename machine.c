/* The machine of 4_machine.hsp, in C.
 *
 *     machine PROGRAM TABLE CERTIFICATE        exit status 0 means accepted
 *
 * It is the ideal machine with two limits: numbers stop at 32 bits, and memory
 * ends. On reaching either, or the end of the certificate, it refuses. So it
 * may refuse where the ideal machine would go on, but should never accept where
 * the ideal machine would not.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { STOP, ACCEPT, LOAD, STORE, INC, DEC, JZ, JMP, LT, EQ };
enum { REG, CERT, START, OP, K, KA, KB, BANKS = 11 };

typedef struct { uint32_t *at; size_t size; } Bank;
static Bank M[BANKS];
static uint32_t code[1000][4];
static uint32_t length;
static uint64_t steps;

static _Noreturn void refuse(const char *why) {
    printf("REFUSED after %llu steps: %s\n", (unsigned long long)steps, why);
    exit(1);
}

static uint32_t get(uint32_t b, uint32_t i) {
    if (b >= BANKS) refuse("no such bank");
    if (i < M[b].size) return M[b].at[i];
    if (b == CERT) refuse("the certificate ended");
    return 0;                                   /* memory starts out zero */
}

static void put(uint32_t b, uint32_t i, uint32_t x) {
    if (b >= BANKS) refuse("no such bank");
    if (i >= M[b].size) {
        size_t size = (size_t)i * 2 + 64;
        uint32_t *at = realloc(M[b].at, size * sizeof *at);
        if (!at) refuse("out of memory");
        for (size_t j = M[b].size; j < size; j++) at[j] = 0;
        M[b].at = at;
        M[b].size = size;
    }
    M[b].at[i] = x;
}

static FILE *open_file(const char *path, const char *mode) {
    FILE *f = fopen(path, mode);
    if (!f) refuse("cannot open a file");
    return f;
}

static void load(char **path) {
    FILE *f = open_file(path[1], "r");
    int got;
    while ((got = fscanf(f, "%u %u %u %u", &code[length][0], &code[length][1],
                         &code[length][2], &code[length][3])) == 4)
        if (++length == 1000) refuse("the program is too long");
    if (got != EOF) refuse("the program is malformed");
    fclose(f);

    f = open_file(path[2], "r");
    for (int b = START; b <= KB; b++) {         /* five rows: a count, then numbers */
        uint32_t n, x;
        if (fscanf(f, "%u", &n) != 1) refuse("the table is malformed");
        for (uint32_t i = 0; i < n; i++) {
            if (fscanf(f, "%u", &x) != 1) refuse("the table is malformed");
            put(b, i, x);
        }
    }
    fclose(f);

    f = open_file(path[3], "rb");
    fseek(f, 0, SEEK_END);
    size_t n = (size_t)ftell(f) / sizeof(uint32_t);
    rewind(f);
    M[CERT].at = malloc(n * sizeof(uint32_t) + 1);
    if (!M[CERT].at || fread(M[CERT].at, sizeof(uint32_t), n, f) != n)
        refuse("cannot read the certificate");
    M[CERT].size = n;
    fclose(f);
}

int main(int argc, char **argv) {
    if (argc != 4) refuse("usage: machine PROGRAM TABLE CERTIFICATE");
    load(argv);
    for (uint32_t pc = 0;; steps++) {
        if (pc >= length) refuse("ran off the program");
        const uint32_t *i = code[pc], a = i[1], b = i[2], c = i[3];
        uint32_t x;
        switch (i[0]) {
        case STOP:   refuse("the machine stopped");
        case ACCEPT:
            printf("ACCEPTED after %llu steps\n", (unsigned long long)steps);
            return 0;
        case LOAD:   put(REG, a, get(b, get(REG, c))); pc++; break;
        case STORE:  put(a, get(REG, b), get(REG, c)); pc++; break;
        case INC:    x = get(REG, a);
                     if (x == UINT32_MAX) refuse("a number grew too large");
                     put(REG, a, x + 1); pc++; break;
        case DEC:    x = get(REG, a); put(REG, a, x ? x - 1 : 0); pc++; break;
        case JZ:     pc = get(REG, a) ? pc + 1 : b; break;
        case JMP:    pc = a; break;
        case LT:     pc = get(REG, a) < get(REG, b) ? pc + 1 : c; break;
        case EQ:     pc = get(REG, a) == get(REG, b) ? pc + 1 : c; break;
        default:     refuse("no such instruction");
        }
    }
}
