/* What stands between Wave and s2n-tls. */
#pragma once

/* Gets both libraries ready, once for the whole program, and nothing of them runs before. Gives 0 if that went well. */
int wave_tls_ready(void);
