#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "truevm.h"

/* (struct:player str[..16]:name int[0..100]:hp uint16:coins)
 * Every number is an int64_t. A text is its length and room for the longest one,
 * rounded up to 8 bytes. */
typedef struct Player {
    int64_t name_len;
    char name[16];
    int64_t hp;
    int64_t coins;
} Player;

#define PLAYER_TYPE "(struct:player str[..16]:name int[0..100]:hp uint16:coins)"

static Player player(const char *name, int64_t hp, int64_t coins) {
    Player p = {.name_len = (int64_t)strlen(name), .hp = hp, .coins = coins};
    memcpy(p.name, name, strlen(name));
    return p;
}

static TvmArg players(Player *p, size_t n) {
    return (TvmArg){.kind = TVM_INT64_ARRAY, .data = p, .len = n * sizeof *p / 8};
}

static void print(const char *what, const Player *p) {
    printf("%s %.*s hp=%" PRId64 " coins=%" PRId64 "\n", what, (int)p->name_len, p->name, p->hp, p->coins);
}

static int32_t save(void *user, const TvmArg *args, size_t nargs, int64_t *result) {
    (void)user, (void)nargs, (void)result;
    print("save", args[0].data);
    return 0;
}

int main(void) {
    char src[4096], *err = NULL;
    FILE *f = fopen("examples/embed/player.tl", "rb");
    if (!f) return 1;
    size_t len = fread(src, 1, sizeof src, f);
    fclose(f);

    TvmModule *module = NULL;
    TvmInstance *vm = NULL;
    TvmHost *host = tvm_host_new();
    if (tvm_host_grant_with(host, "nil:save player:p " PLAYER_TYPE, save, NULL, &err) != TVM_OK ||
        tvm_compile(src, len, &module, &err) != TVM_OK) {
        tvm_host_free(host);
        goto fail;
    }
    TvmStatus s = tvm_instance_new(module, host, NULL, &vm, &err);
    tvm_module_free(module);
    if (s != TVM_OK) goto fail;

    Player team[] = {player("Лис", 50, 7), player("Ёж", 80, 30), player("Сова", 10, 5)};
    for (int i = 0; i < 2; i++) {
        TvmArg args[] = {players(&team[0], 1), {.kind = TVM_NUMBER, .number = 30}};
        if (tvm_call_with(vm, "hit", args, 2, NULL, &err) != TVM_OK) goto fail;
    }
    print("now", &team[0]);

    TvmArg all = players(team, 3), name;
    if (tvm_call_with(vm, "richest", &all, 1, NULL, &err) != TVM_OK) goto fail;
    tvm_result(vm, &name);
    printf("richest: %.*s\n", (int)name.len, (const char *)name.data);

    team[0].hp = 101; /* the type says 0..100 */
    if (tvm_call_with(vm, "richest", &all, 1, NULL, &err) != TVM_OK) {
        printf("%s\n", err);
        tvm_string_free(err);
    }
    tvm_instance_free(vm);
    return 0;

fail:
    fprintf(stderr, "%s\n", err);
    tvm_string_free(err);
    tvm_instance_free(vm);
    return 1;
}
