#include "trampoline.h"
#include "_cgo_export.h"

/* cgo cannot pass a Go function as a C pointer, so C code sits in between.
 * `user` carries a cgo.Handle, which is a number, not an address. */
static int32_t numbers(void *user, const int64_t *args, size_t nargs, int64_t *result) {
    return truevmCallHost((uintptr_t)user, (int64_t *)args, nargs, result);
}

static int32_t values(void *user, const TvmArg *args, size_t nargs, int64_t *result) {
    return truevmCallHostWith((uintptr_t)user, (TvmArg *)args, nargs, result);
}

TvmStatus grant(TvmHost *host, const char *sig, uintptr_t handle, bool with, char **err) {
    void *user = (void *)handle;
    return with ? tvm_host_grant_with(host, sig, values, user, err) : tvm_host_grant(host, sig, numbers, user, err);
}
