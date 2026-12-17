// twin.c OP N REPS [gmp|twin]: the C sides of tests/bench.bend, on the same numbers.
// gmp: GMP (64-bit limbs). twin: plain C on 32-bit limbs with the library's algorithms
// (addmul_1, schoolbook below 32 limbs and subtractive Karatsuba above, Knuth D).
#include <gmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint32_t u32; typedef uint64_t u64;
static u32 nxt(u32 x) { x ^= x << 13; x ^= x >> 17; x ^= x << 5; return x; }
static u32 limb(u32 v) { u32 t = v & 7; return t == 0 ? 0 : t == 1 ? 0xffffffffu : v; }
// the n limbs gen.bend's limbs(n, s) makes, least significant first
static void num(u32 *a, u32 n, u32 s) { for (u32 i = 0; i < n; i++) { s = nxt(s); a[n - 1 - i] = limb(s); } }
static void to_mpz(mpz_t z, u32 *a, u32 n) { mpz_import(z, n, -1, 4, 0, 0, a); }

// ---- twin
static u32 addmul_1(u32 *r, const u32 *x, u32 n, u32 k) {
  u32 h = 0, f = 0;
  for (u32 i = 0; i < n; i++) {
    u64 e = (u64)x[i] * k + r[i]; u32 l = (u32)e, s = l + h, t = s + f;
    r[i] = t; f = (s < l) | (t < s); h = (u32)(e >> 32);
  }
  return h + f;
}
static u32 add_n(u32 *r, const u32 *x, u32 n, u32 c) { for (u32 i = 0; i < n; i++) { u32 s = r[i] + x[i], t = s + c; c = (s < r[i]) | (t < s); r[i] = t; } return c; }
static u32 sub_n(u32 *r, const u32 *x, u32 n, u32 b) { for (u32 i = 0; i < n; i++) { u32 u = r[i], s = u - x[i]; r[i] = s - b; b = (u < x[i]) | (s < b); } return b; }
static u32 add_1(u32 *r, u32 n, u32 c) { for (u32 i = 0; i < n && c; i++) { r[i] += c; c = r[i] == 0; } return c; }
static u32 sub_1(u32 *r, u32 n, u32 b) { for (u32 i = 0; i < n && b; i++) { u32 u = r[i]; r[i] = u - b; b = u < b; } return b; }
static void neg(u32 *r, u32 n) { u32 c = 1; for (u32 i = 0; i < n; i++) { u32 t = ~r[i] + c; c = t < c; r[i] = t; } }
static void mul_base(u32 *r, const u32 *x, u32 n, const u32 *y, u32 m) { memset(r, 0, n * 4); for (u32 j = 0; j < m; j++) r[j + n] = addmul_1(r + j, x, n, y[j]); }
// r[0..xn+yn) = x y, xn >= yn >= 1; t scratch
static void mulr(u32 *r, const u32 *x, u32 xn, const u32 *y, u32 yn, u32 *t) {
  if (yn < 32) { mul_base(r, x, xn, y, yn); return; }
  u32 h = (xn + 1) / 2;
  if (yn <= h) {
    u32 bn = xn - yn;
    if (bn >= yn) mulr(r + yn, x + yn, bn, y, yn, t); else mulr(r + yn, y, yn, x + yn, bn, t);
    mulr(t, x, yn, y, yn, t + 2 * yn);
    memcpy(r, t, yn * 4); add_1(r + 2 * yn, xn - yn, add_n(r + yn, t + yn, yn, 0));
    return;
  }
  u32 x1n = xn - h, y1n = yn - h, *da = t, *db = t + h, *z1 = t + 2 * h, *tc = t + 4 * h;
  memcpy(da, x, h * 4); u32 sx = sub_1(da + x1n, h - x1n, sub_n(da, x + h, x1n, 0)); if (sx) neg(da, h);
  memcpy(db, y + h, y1n * 4); memset(db + y1n, 0, (h - y1n) * 4); u32 sy = sub_n(db, y, h, 0); if (sy) neg(db, h);
  mulr(z1, da, h, db, h, tc); mulr(r, x, h, y, h, tc); mulr(r + 2 * h, x + h, x1n, y + h, y1n, tc);
  u32 n = xn + yn, m2 = n - 2 * h;
  memcpy(tc, r, 2 * h * 4); tc[2 * h] = 0; add_1(tc + m2, 2 * h + 1 - m2, add_n(tc, r + 2 * h, m2, 0));
  if (sx ^ sy) sub_1(tc + 2 * h, 1, sub_n(tc, z1, 2 * h, 0)); else add_1(tc + 2 * h, 1, add_n(tc, z1, 2 * h, 0));
  u32 l = n - h, k = 2 * h + 1 < l ? 2 * h + 1 : l; add_1(r + h + k, l - k, add_n(r + h, tc, k, 0));
}
// Knuth D: q[0..n-m] , u (n+1 limbs, shifted) remainder, v shifted
static void knuth(u32 *q, u32 *u, u32 *v, u32 n, u32 m) {
  u32 v1 = v[m - 1], v2 = v[m - 2];
  for (int j = n - m; j >= 0; j--) {
    u64 p = ((u64)u[j + m] << 32) | u[j + m - 1]; u64 qh, rh;
    if (u[j + m] == v1) { qh = 0xffffffffu; rh = (u64)u[j + m - 1] + v1; } else { qh = p / v1; rh = p % v1; }
    while (rh < (1ull << 32) && qh * v2 > ((rh << 32) | u[j + m - 2])) { qh--; rh += v1; }
    u32 h = 0, f = 0;
    for (u32 i = 0; i < m; i++) { u64 e = (u64)v[i] * qh + (u32)~u[j + i]; u32 l = (u32)e, s = l + h, t = s + f; u[j + i] = ~t; f = (s < l) | (t < s); h = e >> 32; }
    u32 c = h + f;
    if (u[j + m] < c) { qh--; add_n(u + j, v, m, 0); }
    u[j + m] = 0; q[j] = qh;
  }
}
static u32 divmod(u32 *x, u32 n, const u32 *y, u32 m, u32 *q, u32 *u, u32 *v) {
  u32 s = __builtin_clz(y[m - 1]);
  for (u32 i = 0; i < m; i++) v[i] = (y[i] << s) | (s && i ? y[i - 1] >> (32 - s) : 0);
  for (u32 i = 0; i <= n; i++) u[i] = (i < n ? x[i] << s : 0) | (s && i ? x[i - 1] >> (32 - s) : 0);
  knuth(q, u, v, n, m);
  return q[0] + u[0];
}

int main(int argc, char **argv) {
  int op = atoi(argv[1]); u32 n = atoi(argv[2]), reps = atoi(argv[3]); int gmp = argc > 4 && !strcmp(argv[4], "gmp");
  u32 *x = calloc(4 * n + 64, 4), *y = calloc(4 * n + 64, 4), *r = calloc(4 * n + 64, 4), *t = calloc(16 * n + 256, 4), *q = calloc(4 * n + 64, 4);
  u32 acc = 0, xn = op == 3 ? 2 * n : op == 4 ? n + 1 : n;
  num(x, xn, 1); num(y, n, 2); if (y[n - 1] == 0) y[n - 1] = 1;
  if (gmp) {
    mpz_t a, b, c, d; mpz_inits(a, b, c, d, NULL); to_mpz(a, x, xn); to_mpz(b, y, n);
    if (op == 0) { mp_limb_t *ap = calloc(n, 8), *bp = calloc(n, 8); memcpy(ap, x, n * 4); memcpy(bp, y, n * 4);
      for (u32 i = 0; i < reps; i++) acc += mpn_addmul_1(ap, bp, n / 2, 3); }
    for (u32 i = 0; i < reps; i++) {
      if (op == 1) mpz_mul(c, a, b); else if (op == 2) mpz_mul(c, a, a);
      else if (op == 3 || op == 4) mpz_tdiv_qr(c, d, a, b);
      else if (op == 5) { char *s = mpz_get_str(NULL, 10, a); acc += strlen(s); free(s); }
      else if (op == 6) { static char *s; if (!s) s = mpz_get_str(NULL, 10, a); mpz_set_str(c, s, 10); }
      if (op >= 1 && op <= 6 && op != 5) acc += mpz_get_ui(c);
    }
  } else {
    for (u32 i = 0; i < reps; i++) {
      if (op == 0) acc += addmul_1(x, y, n, 3);
      else if (op == 1) { mulr(r, x, n, y, n, t); acc += r[0]; }
      else if (op == 2) { mulr(r, x, n, x, n, t); acc += r[0]; }
      else if (op == 3 || op == 4) acc += divmod(x, xn, y, n, q, r, t);
    }
  }
  printf("%u\n", acc);
  return 0;
}
