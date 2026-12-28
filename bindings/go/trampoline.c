#include "trampoline.h"
#include "_cgo_export.h"

/* cgo cannot pass a Go function as a C pointer, so C code sits in between.
 * `user` carries a cgo.Handle, which is a number, not an address. */
static int32_t trampoline(void *user, const int64_t *args, size_t nargs, int64_t *result) {
    return truevmCallHost((uintptr_t)user, (int64_t *)args, nargs, result);
}

TvmStatus grant(TvmHost *host, const char *sig, uintptr_t handle, char **err) {
    return tvm_host_grant(host, sig, trampoline, (void *)handle, err);
}
