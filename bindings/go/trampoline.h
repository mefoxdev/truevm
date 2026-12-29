#include <stdbool.h>
#include "truevm.h"

TvmStatus grant(TvmHost *host, const char *sig, uintptr_t handle, bool with, char **err);
