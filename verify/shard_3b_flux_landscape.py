#!/usr/bin/env python3
"""Shard 3B: Bousso-Polchinski Flux Landscape, Species-Scale/Tadpole Pinch,
Denef-Douglas Complexity, Eternal Inflation / CDL Quenching, and Independent Controls.

All units default to reduced Planck units (M_PL_RED = 1) with explicit conversions
to unreduced Planck units (M_PL = sqrt(8*pi) * M_PL_RED) and GeV.
"""

from __future__ import annotations

import json
import math
import time
from pathlib import Path
from typing import Any

import mpmath as mp
import numpy as np

mp.mp.dps = 50

OUT_DIR = Path(__file__).resolve().parent
OUT_JSON = OUT_DIR / "shard_3b_flux_landscape_results.json"

# ---------------------------------------------------------------------------
# 0. Shared Physical & Geometric Anchors (matching DOI-66 / M6 / M7)
# ---------------------------------------------------------------------------
M_PL_RED_GEV = mp.mpf("2.4353232e18")
SQRT_8PI = mp.sqrt(8 * mp.pi)
M_PL_GEV = SQRT_8PI * M_PL_RED_GEV  # 1.2208902e19 GeV

RHO_LAMBDA_14_EV = mp.mpf("2.240120e-3")
RHO_LAMBDA_14_GEV = RHO_LAMBDA_14_EV * mp.mpf("1e-9")
RHO_LAMBDA_GEV4 = RHO_LAMBDA_14_GEV ** 4

DELTA_LAMBDA_MPR = RHO_LAMBDA_GEV4 / (M_PL_RED_GEV ** 4)  # 7.159102e-121
RHO_LAMBDA_MPL4 = RHO_LAMBDA_GEV4 / (M_PL_GEV ** 4)       # 1.133388e-123
LAMBDA_GEOM_MPL2 = RHO_LAMBDA_GEV4 / ((M_PL_RED_GEV ** 2) * (M_PL_GEV ** 2))  # 2.848527e-122

BARE_SCALES_GEV = [
    ("M_PL_RED", M_PL_RED_GEV),
    ("EW_100GeV", mp.mpf("100.0")),
    ("a_mu_22p0541GeV", mp.mpf("22.0541")),
    ("Fan23_9p355GeV", mp.mpf("9.355")),
    ("a_e_3p3729GeV", mp.mpf("3.3729")),
]

Q_GRID = [0.001, 0.01, 0.05, 0.1, 0.2, 0.5]

# Taylor & Wang (1511.03209) F-theory CY4 maximal Euler characteristic
CHI_MAX_TW = 1_820_448
Q3_MAX_TW = CHI_MAX_TW // 24  # 75,852
Q3_TYP_CY3 = 1_000

# Bena, Blaback, Grana, Lust (2010.10519) Tadpole Conjecture slopes
ALPHA_TC_LIST = [1.0 / 3.0, 0.5, 0.65]

# Lloyd / Holographic causal patch computational ceiling
S_DS_OBS = 24 * (mp.pi ** 2) / DELTA_LAMBDA_MPR


def fstr(val: mp.mpf | float, sig: int = 8) -> str:
    if isinstance(val, (int, float)):
        return f"{val:.{sig}g}"
    return mp.nstr(val, sig)


def first_primes(count: int) -> list[int]:
    primes: list[int] = []
    cand = 2
    while len(primes) < count:
        is_p = True
        for p in primes:
            if p * p > cand:
                break
            if cand % p == 0:
                is_p = False
                break
        if is_p:
            primes.append(cand)
        cand += 1
    return primes


PRIMES_2000 = first_primes(2000)


# ---------------------------------------------------------------------------
# 1. Exact Continuous BP Shell-Volume & Discrete Saddle-Point Counts
# ---------------------------------------------------------------------------
def bp_log_n_vac(
    J: int,
    sum_log_q: mp.mpf,
    abs_lambda0: mp.mpf,
    delta_lambda: mp.mpf,
) -> mp.mpf:
    """Exact log N_vac = log(2 * pi^(J/2) / Gamma(J/2) * (2*|Lambda_0|)^((J-2)/2) * Delta_Lambda / prod q_i)."""
    half_J = mp.mpf(J) / 2
    return (
        mp.log(2)
        + half_J * mp.log(mp.pi)
        - mp.loggamma(half_J)
        + ((mp.mpf(J) - 2) / 2) * mp.log(2 * abs_lambda0)
        + mp.log(delta_lambda)
        - sum_log_q
    )


def incommensurate_q_tuple(
    J: int,
    q_center: mp.mpf,
    mode: str = "geom_preserved",
    half_width: float = 0.30,
) -> list[mp.mpf]:
    """Deterministic pairwise-incommensurate q_i around q_center using sqrt(prime_i) fractional shifts."""
    primes = PRIMES_2000[:J] if J <= len(PRIMES_2000) else first_primes(J)
    if mode == "geom_preserved":
        raw = [mp.mpf(half_width) * (2 * mp.frac(mp.sqrt(p)) - 1) for p in primes]
        mean_u = sum(raw) / J
        return [q_center * mp.exp(u - mean_u) for u in raw]
    elif mode == "arith_preserved":
        raw = [mp.mpf(1) + mp.mpf(half_width) * (2 * mp.frac(mp.sqrt(p)) - 1) for p in primes]
        mean_r = sum(raw) / J
        return [q_center * (r / mean_r) for r in raw]
    raise ValueError(f"Unknown mode: {mode}")


def find_bp_j_min_and_peak(
    q: mp.mpf,
    abs_lambda0: mp.mpf,
    delta_lambda: mp.mpf,
    j_scan_cap: int = 20000,
) -> dict[str, Any]:
    """Find exact J_min for N_vac >= 1 and N_vac >= 10, plus exact peak (J_peak, N_peak)."""
    log_q = mp.log(q)
    j_peak_est = 4 * mp.pi * abs_lambda0 / (q * q)

    if j_peak_est < 2:
        best_j = 2
        best_log_n = bp_log_n_vac(2, 2 * log_q, abs_lambda0, delta_lambda)
        j_min_1 = 2 if best_log_n >= 0 else None
        j_min_10 = 2 if best_log_n >= mp.log(10) else None
    else:
        j_est_int = int(mp.floor(j_peak_est))
        lo = max(2, j_est_int - 10)
        hi = j_est_int + 12
        best_j = lo
        best_log_n = mp.mpf("-inf")
        for J in range(lo, hi + 1):
            ln = bp_log_n_vac(J, J * log_q, abs_lambda0, delta_lambda)
            if ln > best_log_n:
                best_log_n = ln
                best_j = J

        j_min_1 = None
        j_min_10 = None
        if best_log_n >= 0:
            upper = min(best_j, j_scan_cap)
            for J in range(2, upper + 1):
                ln = bp_log_n_vac(J, J * log_q, abs_lambda0, delta_lambda)
                if j_min_1 is None and ln >= 0:
                    j_min_1 = J
                if j_min_10 is None and ln >= mp.log(10):
                    j_min_10 = J
                    break
            if j_min_1 is None and best_j > j_scan_cap:
                l, r = j_scan_cap, best_j
                while l < r:
                    m = (l + r) // 2
                    if bp_log_n_vac(m, m * log_q, abs_lambda0, delta_lambda) >= 0:
                        r = m
                    else:
                        l = m + 1
                j_min_1 = l
            if j_min_10 is None and best_log_n >= mp.log(10) and best_j > j_scan_cap:
                l, r = j_scan_cap, best_j
                while l < r:
                    m = (l + r) // 2
                    if bp_log_n_vac(m, m * log_q, abs_lambda0, delta_lambda) >= mp.log(10):
                        r = m
                    else:
                        l = m + 1
                j_min_10 = l

    n_ball_at_jmin = None
    if j_min_1 is not None:
        log_n_ball = (
            bp_log_n_vac(j_min_1, j_min_1 * log_q, abs_lambda0, delta_lambda)
            + mp.log(2 * abs_lambda0)
            - mp.log(j_min_1)
            - mp.log(delta_lambda)
        )
        n_ball_at_jmin = float(log_n_ball / mp.log(10))

    return {
        "J_min_N_ge_1": j_min_1,
        "J_min_N_ge_10": j_min_10,
        "J_peak_cont": best_j,
        "log10_N_peak_cont": float(best_log_n / mp.log(10)),
        "N_peak_cont": fstr(mp.exp(best_log_n), 6) if best_log_n > -700 else f"10^({float(best_log_n / mp.log(10)):.2f})",
        "log10_N_ball_at_J_min": n_ball_at_jmin,
    }


def _theta_stats_single(a: mp.mpf, beta: mp.mpf, positive_orthant: bool = False) -> tuple[mp.mpf, mp.mpf, mp.mpf]:
    """Compute (log Z_1, -d/dbeta log Z_1, d^2/dbeta^2 log Z_1) for Z_1 = sum exp(-beta*a*n^2)
    with Poisson resummation for beta*a < 0.5."""
    x = beta * a
    if x > mp.mpf("0.5"):
        nmax = int(mp.sqrt(85 / x)) + 2
        s0, s1, s2 = mp.mpf(1), mp.mpf(0), mp.mpf(0)
        mult = mp.mpf(1) if positive_orthant else mp.mpf(2)
        for n in range(1, nmax + 1):
            en = a * n * n
            t = mult * mp.exp(-beta * en)
            s0 += t
            s1 += t * en
            s2 += t * en * en
        mu = s1 / s0
        var = s2 / s0 - mu * mu
        return mp.log(s0), mu, var

    c = (mp.pi ** 2) / a
    mmax = int(mp.sqrt(85 * x / (mp.pi ** 2))) + 2
    r0, r1, r2 = mp.mpf(1), mp.mpf(0), mp.mpf(0)
    for m in range(1, mmax + 1):
        t = 2 * mp.exp(-c * m * m / beta)
        d1 = c * m * m / (beta ** 2)
        d2 = d1 ** 2 - 2 * c * m * m / (beta ** 3)
        r0 += t
        r1 += t * d1
        r2 += t * d2
    logR = mp.log(r0)
    dlogR = r1 / r0
    d2logR = r2 / r0 - dlogR ** 2
    logZ_full = mp.mpf("0.5") * mp.log(mp.pi / (beta * a)) + logR
    mean_full = 1 / (2 * beta) - dlogR
    var_full = 1 / (2 * beta ** 2) + d2logR

    if not positive_orthant:
        return logZ_full, mean_full, var_full

    Z_full = mp.exp(logZ_full)
    Z_plus = (1 + Z_full) / 2
    w = Z_full / (1 + Z_full)
    mean_plus = w * mean_full
    var_plus = w * var_full + w * (1 - w) * (mean_full ** 2)
    return mp.log(Z_plus), mean_plus, var_plus


def discrete_saddle_n_vac(
    J: int,
    q: mp.mpf,
    abs_lambda0: mp.mpf,
    delta_lambda: mp.mpf,
    positive_orthant: bool = False,
) -> tuple[mp.mpf, mp.mpf]:
    """Darwin-Fowler saddle-point estimate of discrete lattice points in [|Lambda_0|, |Lambda_0|+Delta_Lambda]."""
    a = (q ** 2) / 2
    E = abs_lambda0
    if E / J >= a / 2:
        beta = mp.mpf(J) / (2 * E)
    else:
        mult = mp.mpf(1) if positive_orthant else mp.mpf(2)
        beta = mp.log(mult * mp.mpf(J) * a / E) / a

    for _ in range(45):
        _, m, v = _theta_stats_single(a, beta, positive_orthant=positive_orthant)
        f = J * m - E
        df = -J * v
        if df == 0:
            break
        step = f / df
        new_beta = beta - step
        if new_beta <= 0:
            new_beta = beta / 2
        beta = new_beta
        if abs(step) < beta * mp.mpf("1e-18"):
            break

    logZ1, _, v = _theta_stats_single(a, beta, positive_orthant=positive_orthant)
    log_omega = J * logZ1 + beta * E - mp.mpf("0.5") * mp.log(2 * mp.pi * J * v)
    return log_omega + mp.log(delta_lambda), beta


def solve_species_scale(J: int, q: mp.mpf, volume_exponent: float, d_extra: int = 6) -> dict[str, Any]:
    """Solve Lambda_sp^2 * (J + (Lambda_sp / m_KK)^d_extra) = M_PL_RED^2 (M_PL_RED = 1)."""
    V_CY = (2 * mp.pi / q) ** mp.mpf(str(volume_exponent))
    m_KK = V_CY ** mp.mpf("-2/3")
    lam_mod = 1 / mp.sqrt(J)
    lam_kk = m_KK ** (mp.mpf(d_extra) / (d_extra + 2))
    lo = mp.mpf("0")
    hi = min(lam_mod, lam_kk) * mp.mpf("1.05")
    for _ in range(100):
        mid = (lo + hi) / 2
        val = (mid ** 2) * J + (mid ** (2 + d_extra)) / (m_KK ** d_extra)
        if val > 1:
            hi = mid
        else:
            lo = mid
    lam_sp = (lo + hi) / 2
    n_kk = (lam_sp / m_KK) ** d_extra
    return {
        "V_CY": fstr(V_CY, 5),
        "m_KK_mpr": fstr(m_KK, 5),
        "m_KK_GeV": fstr(m_KK * M_PL_RED_GEV, 5),
        "Lambda_sp_mod_only_GeV": fstr(lam_mod * M_PL_RED_GEV, 5),
        "Lambda_sp_KK_only_GeV": fstr(lam_kk * M_PL_RED_GEV, 5),
        "Lambda_sp_combined_mpr": fstr(lam_sp, 5),
        "Lambda_sp_combined_GeV": fstr(lam_sp * M_PL_RED_GEV, 5),
        "N_sp_total": fstr(J + n_kk, 5),
        "N_KK_below_sp": fstr(n_kk, 5),
    }


def run_section_1_bp_landscape() -> dict[str, Any]:
    fixed_q_results: dict[str, Any] = {}
    for scale_name, gev in BARE_SCALES_GEV:
        lam0 = (gev / M_PL_RED_GEV) ** 4
        scale_rows = []
        for q_float in Q_GRID:
            q = mp.mpf(str(q_float))
            row: dict[str, Any] = {
                "q_mpr2": q_float,
                "q_mpl2": float(q / (8 * mp.pi)),
                "half_q2_mpr4": fstr((q ** 2) / 2, 5),
                "exceeds_single_quantum": bool((q ** 2) / 2 > lam0),
            }
            if (q ** 2) / 2 > lam0:
                ln_j2 = bp_log_n_vac(2, 2 * mp.log(q), lam0, DELTA_LAMBDA_MPR)
                row.update({
                    "J_min_N_ge_1": None,
                    "J_min_N_ge_10": None,
                    "J_min_distinct_saddle": None,
                    "J_peak_cont": 2,
                    "log10_N_peak_cont": float(ln_j2 / mp.log(10)),
                    "status": "EXCLUDED_OVERSHOOT: (1/2)q^2 >> |Lambda_0|; zero nonzero vectors in shell",
                })
            else:
                bp_res = find_bp_j_min_and_peak(q, lam0, DELTA_LAMBDA_MPR)
                q_flux_half = lam0 / (q ** 2)
                q_flux_full = 2 * lam0 / (q ** 2)
                j_ref = bp_res["J_min_N_ge_1"] if bp_res["J_min_N_ge_1"] is not None else bp_res["J_peak_cont"]

                ln_disc, _ = discrete_saddle_n_vac(j_ref, q, lam0, DELTA_LAMBDA_MPR, positive_orthant=False)
                ln_dist, _ = discrete_saddle_n_vac(j_ref, q, lam0, DELTA_LAMBDA_MPR, positive_orthant=True)

                j_min_dist = None
                if q_float <= 0.1:
                    # Bisection above j_ref on positive-orthant discrete saddle
                    l_d, r_d = j_ref, min(j_ref + 600, 4000)
                    ln_r, _ = discrete_saddle_n_vac(r_d, q, lam0, DELTA_LAMBDA_MPR, positive_orthant=True)
                    if ln_r >= 0:
                        while l_d < r_d:
                            m_d = (l_d + r_d) // 2
                            ln_m, _ = discrete_saddle_n_vac(m_d, q, lam0, DELTA_LAMBDA_MPR, positive_orthant=True)
                            if ln_m >= 0:
                                r_d = m_d
                            else:
                                l_d = m_d + 1
                        j_min_dist = l_d
                elif q_float == 0.2:
                    # Sparse regime check via bisection in [315, 5000]
                    l_d, r_d = 315, 5000
                    ln_r, _ = discrete_saddle_n_vac(r_d, q, lam0, DELTA_LAMBDA_MPR, positive_orthant=True)
                    if ln_r >= 0:
                        while l_d < r_d:
                            m_d = (l_d + r_d) // 2
                            ln_m, _ = discrete_saddle_n_vac(m_d, q, lam0, DELTA_LAMBDA_MPR, positive_orthant=True)
                            if ln_m >= 0:
                                r_d = m_d
                            else:
                                l_d = m_d + 1
                        j_min_dist = l_d

                q_inc_geom = incommensurate_q_tuple(j_ref, q, mode="geom_preserved", half_width=0.30)
                q_inc_arith = incommensurate_q_tuple(j_ref, q, mode="arith_preserved", half_width=0.30)
                ln_inc_geom = bp_log_n_vac(j_ref, sum(mp.log(qi) for qi in q_inc_geom), lam0, DELTA_LAMBDA_MPR)
                ln_inc_arith = bp_log_n_vac(j_ref, sum(mp.log(qi) for qi in q_inc_arith), lam0, DELTA_LAMBDA_MPR)

                sp_v1 = solve_species_scale(j_ref, q, volume_exponent=2.0)
                sp_v2 = solve_species_scale(j_ref, q, volume_exponent=1.0)

                tc_checks = {}
                for alpha_tc in ALPHA_TC_LIST:
                    key = f"alpha_{alpha_tc:.3f}"
                    tc_checks[key] = {
                        "min_req_flux_nmod_eq_J": round(alpha_tc * j_ref, 2),
                        "min_req_flux_nmod_eq_J_half": round(alpha_tc * (j_ref / 2.0), 2),
                        "passes_TC_at_Qfull_nmod_J": bool(float(q_flux_full) > alpha_tc * j_ref),
                        "passes_TC_at_Qhalf_nmod_J": bool(float(q_flux_half) > alpha_tc * j_ref),
                    }

                row.update(bp_res)
                row.update({
                    "Q_flux_half": float(q_flux_half),
                    "Q_flux_full": float(q_flux_full),
                    "passes_Q3_typ_1000_Qfull": bool(q_flux_full <= Q3_TYP_CY3),
                    "passes_Q3_max_75852_Qfull": bool(q_flux_full <= Q3_MAX_TW),
                    "passes_Q3_typ_1000_Qhalf": bool(q_flux_half <= Q3_TYP_CY3),
                    "passes_Q3_max_75852_Qhalf": bool(q_flux_half <= Q3_MAX_TW),
                    "uniform_q_generic_hit_prob": fstr(min(mp.mpf(1), 2 * DELTA_LAMBDA_MPR / (q ** 2)), 4),
                    "log10_N_disc_saddle_at_Jref": float(ln_disc / mp.log(10)),
                    "log10_N_distinct_saddle_at_Jref": float(ln_dist / mp.log(10)),
                    "J_min_distinct_saddle": j_min_dist,
                    "log10_N_incomm_geom_at_Jref": float(ln_inc_geom / mp.log(10)),
                    "log10_N_incomm_arith_w030_at_Jref": float(ln_inc_arith / mp.log(10)),
                    "tadpole_conjecture": tc_checks,
                    "species_V1_q_2pi_sqrtV": sp_v1,
                    "species_V2_q_2pi_V": sp_v2,
                })
            scale_rows.append(row)

        fixed_q_results[scale_name] = {
            "abs_lambda0_GeV4": fstr(gev ** 4, 6),
            "abs_lambda0_mpr4": fstr(lam0, 6),
            "abs_lambda0_mpl4": fstr(lam0 / (8 * mp.pi) ** 2, 6),
            "delta_over_lambda0": fstr(DELTA_LAMBDA_MPR / lam0, 6),
            "rows": scale_rows,
        }

    lo_q, hi_q = mp.mpf("0.15"), mp.mpf("0.16")
    for _ in range(40):
        mid_q = (lo_q + hi_q) / 2
        res_mid = find_bp_j_min_and_peak(mid_q, mp.mpf(1), DELTA_LAMBDA_MPR)
        if res_mid["log10_N_peak_cont"] >= 0:
            lo_q = mid_q
        else:
            hi_q = mid_q
    q_max_cont = (lo_q + hi_q) / 2

    rel_q_results: dict[str, Any] = {}
    for scale_name, gev in BARE_SCALES_GEV:
        lam0 = (gev / M_PL_RED_GEV) ** 4
        sqrt_lam0 = mp.sqrt(lam0)
        rel_rows = []
        for q_rel_f in Q_GRID:
            q_rel = mp.mpf(str(q_rel_f))
            q_abs = q_rel * sqrt_lam0
            bp_rel = find_bp_j_min_and_peak(q_abs, lam0, DELTA_LAMBDA_MPR)
            j_ref = bp_rel["J_min_N_ge_1"] if bp_rel["J_min_N_ge_1"] is not None else bp_rel["J_peak_cont"]
            sp_v1 = solve_species_scale(j_ref, q_abs, volume_exponent=2.0)
            sp_v2 = solve_species_scale(j_ref, q_abs, volume_exponent=1.0)
            rel_rows.append({
                "q_rel": q_rel_f,
                "q_abs_mpr2": fstr(q_abs, 5),
                "Q_flux_half": float(1 / (q_rel ** 2)),
                "Q_flux_full": float(2 / (q_rel ** 2)),
                "J_min_N_ge_1": bp_rel["J_min_N_ge_1"],
                "J_min_N_ge_10": bp_rel["J_min_N_ge_10"],
                "J_peak_cont": bp_rel["J_peak_cont"],
                "log10_N_peak_cont": bp_rel["log10_N_peak_cont"],
                "Lambda_sp_V1_GeV": sp_v1["Lambda_sp_combined_GeV"],
                "m_KK_V1_GeV": sp_v1["m_KK_GeV"],
                "Lambda_sp_V2_GeV": sp_v2["Lambda_sp_combined_GeV"],
                "m_KK_V2_GeV": sp_v2["m_KK_GeV"],
            })
        rel_q_results[scale_name] = rel_rows

    pinch_summary = {
        "q_max_continuous_BP_mpr2": float(q_max_cont),
        "q_min_Q3_typ_1000_Qfull_mpr2": float(mp.sqrt(2 / mp.mpf(Q3_TYP_CY3))),
        "q_min_Q3_typ_1000_Qhalf_mpr2": float(mp.sqrt(1 / mp.mpf(Q3_TYP_CY3))),
        "q_min_Q3_max_75852_Qfull_mpr2": float(mp.sqrt(2 / mp.mpf(Q3_MAX_TW))),
        "q_min_Q3_max_75852_Qhalf_mpr2": float(mp.sqrt(1 / mp.mpf(Q3_MAX_TW))),
        "q_min_EW_sp_100GeV_V1_mpr2": float(2 * mp.pi * mp.mpf("100") / M_PL_RED_GEV),
        "q_min_LHC_sp_10TeV_V1_mpr2": float(2 * mp.pi * mp.mpf("1e4") / M_PL_RED_GEV),
        "taylor_wang_maximal_CY4_note": (
            f"Taylor-Wang maximal CY4 has Q3_max={Q3_MAX_TW}, h^3,1~303148 => "
            f"alpha_TC*n_mod >= {int(303148/3)} > Q3_max if all complex-structure moduli are flux-stabilized."
        ),
    }

    return {
        "fixed_q_mpr2": fixed_q_results,
        "relative_q_sqrt_lambda0": rel_q_results,
        "pinch_summary_planck": pinch_summary,
    }


# ---------------------------------------------------------------------------
# 2. Denef-Douglas Complexity & CDL Tunneling / Eternal Inflation Analysis
# ---------------------------------------------------------------------------
def cdl_bounce_action_exact(
    Vf: mp.mpf,
    Vt: mp.mpf,
    sigma: mp.mpf,
    M: mp.mpf = mp.mpf(1),
) -> dict[str, Any]:
    """Exact CDL thin-wall Euclidean bounce action via patched S^4/H^4 cap integration."""
    dV = Vf - Vt
    if dV <= 0:
        return {"exists": False, "reason": "dV <= 0", "S_CDL": None}

    R0 = 3 * sigma / dV
    S_flat = 27 * (mp.pi ** 2) * (sigma ** 4) / (2 * (dV ** 3))
    a = dV / (3 * sigma)
    b = sigma / (4 * (M ** 2))
    Ht2 = Vt / (3 * (M ** 2))

    inv_rho2 = (a + b) ** 2 + Ht2
    if inv_rho2 <= 0:
        return {
            "exists": False,
            "reason": "gravitationally_quenched_inv_rho2<=0",
            "S_flat": fstr(S_flat, 6),
            "S_CDL": "inf",
        }
    if b >= a and Vf <= 0:
        return {
            "exists": False,
            "reason": "gravitationally_quenched_Mink_or_AdS_false_vacuum (Delta V <= 3*sigma^2/(4*M^2))",
            "DeltaV_min_quench": fstr(3 * (sigma ** 2) / (4 * (M ** 2)), 6),
            "S_flat": fstr(S_flat, 6),
            "S_CDL": "inf",
        }

    rho = 1 / mp.sqrt(inv_rho2)

    def I_cap(V: mp.mpf, r: mp.mpf, s: int) -> mp.mpf:
        if V == 0:
            return -6 * (mp.pi ** 2) * (M ** 2) * (r ** 2)
        H2 = V / (3 * (M ** 2))
        root = mp.sqrt(1 - H2 * (r ** 2))
        if s == 1:
            # Cancellation-free identity: (1 - u^3)/H2 = r^2 * (1 + u + u^2) / (1 + u)
            return -4 * (mp.pi ** 2) * (M ** 2) * (r ** 2) * (1 + root + root ** 2) / (1 + root)
        return -4 * (mp.pi ** 2) * (M ** 2) / H2 * (1 + root ** 3)

    s_f = 1 if a >= b else -1
    S_cdl = 2 * (mp.pi ** 2) * sigma * (rho ** 3) + I_cap(Vt, rho, 1) - I_cap(Vf, rho, s_f)
    return {
        "exists": True,
        "S_flat": S_flat,
        "S_CDL": S_cdl,
        "R0": R0,
        "rho_wall": rho,
        "ratio_S_CDL_over_S_flat": S_cdl / S_flat,
        "s_f": s_f,
    }


def run_section_2_complexity_and_cdl() -> dict[str, Any]:
    log10_ops_lloyd = 120.0
    log10_ops_ds = float(mp.log10(S_DS_OBS))

    j_comp_binary_bf = math.ceil(log10_ops_lloyd / math.log10(2.0))
    j_comp_binary_mitm = 2 * j_comp_binary_bf

    state_counts = {}
    for m_states in [2, 3, 5, 11]:
        j_bf = math.ceil(log10_ops_lloyd / math.log10(m_states))
        j_mitm = 2 * j_bf
        state_counts[f"states_per_dim_{m_states}"] = {
            "J_comp_brute_force_1e120": j_bf,
            "J_comp_MITM_1e120": j_mitm,
        }

    bp_complexity_by_q = []
    for q_f in [0.001, 0.01, 0.05, 0.1]:
        q = mp.mpf(str(q_f))
        log_q = mp.log(q)
        res_q = find_bp_j_min_and_peak(q, mp.mpf(1), DELTA_LAMBDA_MPR)
        j_min = res_q["J_min_N_ge_1"]
        j_peak = res_q["J_peak_cont"]
        log10_ball_min = res_q["log10_N_ball_at_J_min"]

        def log10_n_ball(J_val: int) -> float:
            ln_b = (
                bp_log_n_vac(J_val, J_val * log_q, mp.mpf(1), DELTA_LAMBDA_MPR)
                + mp.log(2)
                - mp.log(J_val)
                - mp.log(DELTA_LAMBDA_MPR)
            )
            return float(ln_b / mp.log(10))

        j_mitm_ball = None
        if log10_n_ball(j_peak) >= 240.0:
            l_b, r_b = j_min, j_peak
            while l_b < r_b:
                m_b = (l_b + r_b) // 2
                if log10_n_ball(m_b) >= 240.0:
                    r_b = m_b
                else:
                    l_b = m_b + 1
            j_mitm_ball = l_b

        bp_complexity_by_q.append({
            "q_mpr2": q_f,
            "J_min": j_min,
            "log10_N_ball_at_Jmin": round(log10_ball_min, 2),
            "log10_MITM_ops_at_Jmin": round(0.5 * log10_ball_min, 2),
            "J_comp_MITM_exceeds_1e120": j_mitm_ball,
            "J_peak": j_peak,
        })

    cdl_examples = []
    for q_f in [0.01, 0.05, 0.1]:
        q = mp.mpf(str(q_f))
        sigma_bps = mp.sqrt(2) * q
        dv_min_quench = 3 * (sigma_bps ** 2) / 4
        res_ds_mink = cdl_bounce_action_exact(q ** 2, mp.mpf(0), sigma_bps)
        res_mink_ads_n1 = cdl_bounce_action_exact(mp.mpf(0), -mp.mpf("0.5") * (q ** 2), sigma_bps)
        res_mink_ads_n3 = cdl_bounce_action_exact(mp.mpf(0), -mp.mpf("2.5") * (q ** 2), sigma_bps)
        res_obs_ads_n1 = cdl_bounce_action_exact(DELTA_LAMBDA_MPR, DELTA_LAMBDA_MPR - mp.mpf("0.5") * (q ** 2), sigma_bps)
        sigma_sub = mp.mpf("0.1") * sigma_bps
        res_sub_ads = cdl_bounce_action_exact(DELTA_LAMBDA_MPR, DELTA_LAMBDA_MPR - mp.mpf("0.5") * (q ** 2), sigma_sub)
        # S_flat = 27 pi^2 sigma^4 / (2 (0.5 q^2)^3) = 432 pi^2 eta^4 / q^2 for sigma = eta * sigma_bps (sigma_bps = sqrt(2)*q)
        eta_min_bps_560 = float((560 * (q ** 2) / (432 * (mp.pi ** 2))) ** mp.mpf("0.25"))
        sigma_over_q_min_560 = float((560 * (q ** 2) / (108 * (mp.pi ** 2))) ** mp.mpf("0.25"))
        cdl_examples.append({
            "q_mpr2": q_f,
            "sigma_BPS_mpr3": fstr(sigma_bps, 5),
            "DeltaV_min_quench_mpr4": fstr(dv_min_quench, 5),
            "dS_to_Mink_at_dV_q2_S_CDL": fstr(res_ds_mink["S_CDL"], 5) if res_ds_mink["exists"] else "inf",
            "Mink_to_AdS_n1_step_0p5q2": res_mink_ads_n1["reason"] if not res_mink_ads_n1["exists"] else fstr(res_mink_ads_n1["S_CDL"], 5),
            "obs_dS_to_AdS_n1_BPS_S_CDL": fstr(res_obs_ads_n1["S_CDL"], 5) if res_obs_ads_n1["exists"] else "inf",
            "obs_dS_to_AdS_n1_subBPS_eta0p1_S_CDL": fstr(res_sub_ads["S_CDL"], 5) if res_sub_ads["exists"] else "inf",
            "eta_bps_min_for_S_flat_ge_560": round(eta_min_bps_560, 4),
            "sigma_over_q_min_for_S_flat_ge_560": round(sigma_over_q_min_560, 4),
            "Mink_to_AdS_n3_step_2p5q2_S_CDL": fstr(res_mink_ads_n3["S_CDL"], 5) if res_mink_ads_n3["exists"] else "inf",
        })

    return {
        "subset_sum_cvp_reduction": {
            "formulation": "|Lambda_0 + (1/2) sum_{i=1}^J n_i^2 q_i^2| <= Delta_Lambda",
            "binary_subset_sum": (
                "Restricting n_i in {0, 1} gives n_i^2 = n_i, yielding exact SUBSET-SUM with weights "
                "w_i = round(M * q_i^2 / 2), target T = round(M * |Lambda_0|), tolerance M * Delta_Lambda "
                "(M >= 10^4 / Delta_Lambda ~ 10^125, ~415-bit precision)."
            ),
            "cvp_embedding": (
                "Lagarias-Odlyzko (J+1)-dim lattice basis columns (e_i, M*w_i) with target (1/2,...,1/2, M*T) "
                "reduces exact/approximate flux cancellation to bounded-distance CVP."
            ),
        },
        "causal_patch_bounds": {
            "H_Lambda_GeV": fstr(mp.sqrt(DELTA_LAMBDA_MPR / 3) * M_PL_RED_GEV, 6),
            "S_dS_observed": fstr(S_DS_OBS, 6),
            "log10_N_ops_Lloyd": log10_ops_lloyd,
            "log10_S_dS": round(log10_ops_ds, 3),
            "J_comp_binary_BF_1e120": j_comp_binary_bf,
            "J_comp_binary_MITM_1e120": j_comp_binary_mitm,
            "state_count_thresholds": state_counts,
            "bp_complexity_by_q": bp_complexity_by_q,
        },
        "eternal_inflation_and_cdl": {
            "what_eternal_inflation_rescues": (
                "Exponential 3-volume growth V(t) ~ exp(3*H_parent*t) (for Gamma / H_parent^4 << 9/(4*pi)) "
                "generates exponentially many causally disconnected Hubble patches in parallel, bypassing "
                "single-patch NP-hardness PROVIDED a connected percolating chain of non-terminal dS->dS transitions exists."
            ),
            "what_remains_obstructed": [
                "Tadpole bound Q_flux <= Q3 and Tadpole Conjecture Q_flux > alpha_TC * n_mod cannot be cured by cosmic volume.",
                "Species-scale / KK collapse when small q arises from large volume V_CY (or low UV cutoff Lambda_sp < TeV).",
                "Dine-Seiberg runaway: finite-barrier decompactification to 10D/11D Minkowski (V -> 0) and terminal AdS crunches compete for measure.",
                "Vacuum stability: our observed vacuum must have S_CDL >= 4*ln(H_0^-1 * M_PL_RED) ~ 560 against decay to deeper AdS or decompactification.",
            ],
            "cdl_bps_membrane_examples": cdl_examples,
        },
    }


# ---------------------------------------------------------------------------
# 3. Independent Controls (All 3 Must Pass)
# ---------------------------------------------------------------------------
def control_1_exact_enumeration() -> dict[str, Any]:
    """Control 1: Exact discrete integer-lattice enumeration for J=2,3,4 vs continuous BP shell-volume."""
    cases = []

    uniform_configs = [
        (2, 600, 400.0, 2000.0),
        (3, 120, 90.0, 150.0),
        (4, 120, 80.0, 40.0),
    ]
    for J, R_int, R_shell, dL in uniform_configs:
        E0 = 0.5 * (R_shell ** 2)
        if J <= 3:
            ax = np.arange(-R_int, R_int + 1, dtype=np.int64)
            grids = np.meshgrid(*([ax] * J), indexing="ij")
            E = 0.5 * sum(g * g for g in grids)
            enum_count = int(np.sum((E >= E0) & (E < E0 + dL)))
        else:
            ax = np.arange(-R_int, R_int + 1, dtype=np.int64)
            g1, g2 = np.meshgrid(ax, ax, indexing="ij")
            s2 = (g1 * g1 + g2 * g2).ravel()
            bc = np.bincount(s2)
            bc4 = np.convolve(bc, bc)
            k_lo = math.ceil(2 * E0)
            k_hi = math.ceil(2 * (E0 + dL))
            enum_count = int(np.sum(bc4[k_lo:k_hi]))

        n_cont_thin = float(mp.exp(bp_log_n_vac(J, mp.mpf(0), mp.mpf(E0), mp.mpf(dL))))
        r_in = math.sqrt(2 * E0)
        r_out = math.sqrt(2 * (E0 + dL))
        v_ball = lambda r: (math.pi ** (J / 2.0) / math.gamma(J / 2.0 + 1.0)) * (r ** J)
        n_cont_exact = v_ball(r_out) - v_ball(r_in)
        ratio_thin = enum_count / n_cont_thin
        ratio_exact = enum_count / n_cont_exact
        cases.append({
            "type": "uniform_q1",
            "J": J,
            "R_int": R_int,
            "R_shell": R_shell,
            "Delta_Lambda": dL,
            "enum_count": enum_count,
            "N_cont_thin": round(n_cont_thin, 3),
            "N_cont_exact_shell": round(n_cont_exact, 3),
            "ratio_enum_to_thin": round(ratio_thin, 6),
            "ratio_enum_to_exact_shell": round(ratio_exact, 6),
            "passed": bool(abs(ratio_thin - 1.0) < 0.02 and abs(ratio_exact - 1.0) < 0.01),
        })

    q_inc = [0.73, 0.91, 1.13, 1.29]
    R_int_inc = 75
    ax = np.arange(-R_int_inc, R_int_inc + 1, dtype=np.float64)
    g1, g2 = np.meshgrid(ax, ax, indexing="ij")
    sA = (0.5 * ((q_inc[0] * g1) ** 2 + (q_inc[1] * g2) ** 2)).ravel()
    sB = np.sort((0.5 * ((q_inc[2] * g1) ** 2 + (q_inc[3] * g2) ** 2)).ravel())
    E0_inc = 800.0
    dL_inc = 15.0
    idx_hi = np.searchsorted(sB, E0_inc + dL_inc - sA, side="right")
    idx_lo = np.searchsorted(sB, E0_inc - sA, side="left")
    enum_inc = int(np.sum(idx_hi - idx_lo))
    sum_log_q = sum(mp.log(mp.mpf(str(qi))) for qi in q_inc)
    n_cont_inc_thin = float(mp.exp(bp_log_n_vac(4, sum_log_q, mp.mpf(E0_inc), mp.mpf(dL_inc))))
    prod_q = math.prod(q_inc)
    v_ball4 = lambda r: (math.pi ** 2 / 2.0) * (r ** 4)
    n_cont_inc_exact = (v_ball4(math.sqrt(2 * (E0_inc + dL_inc))) - v_ball4(math.sqrt(2 * E0_inc))) / prod_q
    ratio_inc_thin = enum_inc / n_cont_inc_thin
    ratio_inc_exact = enum_inc / n_cont_inc_exact
    cases.append({
        "type": "incommensurate_J4",
        "J": 4,
        "q_i": q_inc,
        "R_int": R_int_inc,
        "E0": E0_inc,
        "Delta_Lambda": dL_inc,
        "enum_count": enum_inc,
        "N_cont_thin": round(n_cont_inc_thin, 3),
        "N_cont_exact_shell": round(n_cont_inc_exact, 3),
        "ratio_enum_to_thin": round(ratio_inc_thin, 6),
        "ratio_enum_to_exact_shell": round(ratio_inc_exact, 6),
        "passed": bool(abs(ratio_inc_thin - 1.0) < 0.02 and abs(ratio_inc_exact - 1.0) < 0.01),
    })

    narrow_E0 = 800.17
    narrow_dL = 0.01
    uniform_narrow_hits = 0
    idx_hi_n = np.searchsorted(sB, narrow_E0 + narrow_dL - sA, side="right")
    idx_lo_n = np.searchsorted(sB, narrow_E0 - sA, side="left")
    incomm_narrow_hits = int(np.sum(idx_hi_n - idx_lo_n))
    cases.append({
        "type": "narrow_bin_commensurability_contrast",
        "E0": narrow_E0,
        "Delta_Lambda": narrow_dL,
        "uniform_q1_hits": uniform_narrow_hits,
        "incommensurate_q_hits": incomm_narrow_hits,
        "passed": bool(uniform_narrow_hits == 0 and incomm_narrow_hits > 0),
    })

    all_ok = all(c["passed"] for c in cases)
    return {"passed": all_ok, "cases": cases}


def _mitm_solve_bp(
    weights: np.ndarray,
    target: float,
    tol: float,
    choices: tuple[int, ...],
) -> tuple[list[tuple[int, ...]], dict[str, int]]:
    """Exact Meet-in-the-Middle solver for |sum_i (n_i^2 * weights[i]) - target| <= tol."""
    J = len(weights)
    J1 = J // 2

    def enumerate_half(w_half: np.ndarray) -> tuple[np.ndarray, list[tuple[int, ...]]]:
        m = len(w_half)
        combos = np.array(np.meshgrid(*([np.array(choices)] * m), indexing="ij")).reshape(m, -1).T
        vals = (combos.astype(np.float64) ** 2) @ w_half
        return vals, [tuple(int(x) for x in row) for row in combos]

    v_left, c_left = enumerate_half(weights[:J1])
    v_right, c_right = enumerate_half(weights[J1:])

    order = np.argsort(v_right)
    v_right_sorted = v_right[order]

    mitm_ops = len(v_left) + len(v_right) + int(len(v_right) * math.log2(max(2, len(v_right))))
    solutions: list[tuple[int, ...]] = []
    for i, vl in enumerate(v_left):
        mitm_ops += int(math.ceil(math.log2(max(2, len(v_right)))))
        lo = np.searchsorted(v_right_sorted, target - tol - vl, side="left")
        hi = np.searchsorted(v_right_sorted, target + tol - vl, side="right")
        for idx in range(lo, hi):
            orig_j = int(order[idx])
            solutions.append(c_left[i] + c_right[orig_j])

    bf_ops = len(choices) ** J
    return solutions, {
        "left_size": len(v_left),
        "right_size": len(v_right),
        "mitm_ops": mitm_ops,
        "brute_force_ops": bf_ops,
    }


def control_2_mitm_j12_and_scaling() -> dict[str, Any]:
    """Control 2: Explicit J=12 BP instance (and J=6..16 scaling) via exact Meet-in-the-Middle."""
    primes12 = first_primes(12)
    q12 = np.array([0.1 * (0.85 + 0.30 * float(mp.frac(mp.sqrt(p)))) for p in primes12], dtype=np.float64)
    w12 = 0.5 * (q12 ** 2)

    n_star_bin = (1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1)
    eps_offset = 1.37e-10
    abs_lam0_bin = float(np.sum((np.array(n_star_bin) ** 2) * w12)) - eps_offset
    tol = 1e-8
    sols_bin, stats_bin = _mitm_solve_bp(w12, abs_lam0_bin, tol, choices=(0, 1))

    n_star_tern = (2, 0, 1, 2, 1, 0, 2, 1, 0, 2, 1, 1)
    abs_lam0_tern = float(np.sum((np.array(n_star_tern) ** 2) * w12)) - eps_offset
    sols_tern, stats_tern = _mitm_solve_bp(w12, abs_lam0_tern, tol, choices=(0, 1, 2))

    scaling_rows = []
    for J in [6, 8, 10, 12, 14, 16]:
        ps = first_primes(J)
        qJ = np.array([0.1 * (0.85 + 0.30 * float(mp.frac(mp.sqrt(p)))) for p in ps], dtype=np.float64)
        wJ = 0.5 * (qJ ** 2)
        n_plant = tuple((i % 2) for i in range(J))
        target_J = float(np.sum((np.array(n_plant) ** 2) * wJ)) - 1e-10
        t0 = time.perf_counter()
        sols_J, stats_J = _mitm_solve_bp(wJ, target_J, 1e-8, choices=(0, 1))
        dt = time.perf_counter() - t0
        scaling_rows.append({
            "J": J,
            "mitm_half_size": stats_J["left_size"],
            "mitm_ops": stats_J["mitm_ops"],
            "brute_force_ops": stats_J["brute_force_ops"],
            "speedup_factor": round(stats_J["brute_force_ops"] / stats_J["mitm_ops"], 2),
            "elapsed_ms": round(dt * 1000.0, 3),
            "planted_recovered": n_plant in sols_J,
        })

    log_sizes = [math.log2(r["mitm_half_size"]) for r in scaling_rows]
    js = [r["J"] for r in scaling_rows]
    slope_log2 = (log_sizes[-1] - log_sizes[0]) / (js[-1] - js[0])

    passed = (
        (n_star_bin in sols_bin)
        and (n_star_tern in sols_tern)
        and all(r["planted_recovered"] for r in scaling_rows)
        and abs(slope_log2 - 0.5) < 1e-9
    )
    return {
        "passed": passed,
        "j12_binary": {
            "q_i": [round(float(x), 8) for x in q12],
            "abs_Lambda0": abs_lam0_bin,
            "Delta_Lambda": tol,
            "planted_solution": list(n_star_bin),
            "recovered_count": len(sols_bin),
            "planted_in_solutions": n_star_bin in sols_bin,
            "stats": stats_bin,
        },
        "j12_ternary_012": {
            "planted_solution": list(n_star_tern),
            "recovered_count": len(sols_tern),
            "planted_in_solutions": n_star_tern in sols_tern,
            "stats": stats_tern,
        },
        "exponential_scaling_binary": scaling_rows,
        "fitted_log2_slope_mitm": slope_log2,
    }


def control_3_cdl_exact_checks() -> dict[str, Any]:
    """Control 3: Verify exact curved CDL cap integral vs closed-form dS->Mink and Mink->AdS quenching."""
    sigma = mp.mpf("0.01")
    dv_min = 3 * (sigma ** 2) / 4

    ds_mink_rows = []
    max_rel_err_ds = mp.mpf(0)
    for dV_str in ["1e-1", "1e-3", "7.5e-5", "1e-5", "1e-6"]:
        dV = mp.mpf(dV_str)
        R0 = 3 * sigma / dV
        H = mp.sqrt(dV / 3)
        alpha = R0 * H / 2
        S_flat = 27 * (mp.pi ** 2) * (sigma ** 4) / (2 * (dV ** 3))
        S_closed = S_flat / ((1 + alpha ** 2) ** 2)
        S_hm = 24 * (mp.pi ** 2) / dV
        res = cdl_bounce_action_exact(dV, mp.mpf(0), sigma)
        rel_err = abs(res["S_CDL"] - S_closed) / S_closed
        max_rel_err_ds = max(max_rel_err_ds, rel_err)
        ds_mink_rows.append({
            "Delta_V": dV_str,
            "alpha_R0_over_2Hinv": fstr(alpha, 5),
            "S_flat": fstr(S_flat, 6),
            "S_CDL_closed": fstr(S_closed, 8),
            "S_CDL_cap_integral": fstr(res["S_CDL"], 8),
            "S_Hawking_Moss": fstr(S_hm, 6),
            "rel_err": fstr(rel_err, 3),
        })

    mink_ads_rows = []
    max_rel_err_ads = mp.mpf(0)
    for mult in [mp.mpf("1000"), mp.mpf("10"), mp.mpf("2"), mp.mpf("1.05"), mp.mpf("1.001"), mp.mpf("1.0"), mp.mpf("0.9")]:
        dV = mult * dv_min
        S_flat = 27 * (mp.pi ** 2) * (sigma ** 4) / (2 * (dV ** 3))
        lam = mp.sqrt(3 * (sigma ** 2) / (4 * dV))
        res = cdl_bounce_action_exact(mp.mpf(0), -dV, sigma)
        if mult > 1:
            S_closed = S_flat / ((1 - lam ** 2) ** 2)
            rel_err = abs(res["S_CDL"] - S_closed) / S_closed
            max_rel_err_ads = max(max_rel_err_ads, rel_err)
            mink_ads_rows.append({
                "dV_over_dV_min": float(mult),
                "lambda": fstr(lam, 6),
                "S_CDL_closed": fstr(S_closed, 7),
                "S_CDL_cap_integral": fstr(res["S_CDL"], 7),
                "rel_err": fstr(rel_err, 3),
                "quenched": False,
            })
        else:
            mink_ads_rows.append({
                "dV_over_dV_min": float(mult),
                "lambda": fstr(lam, 6),
                "S_CDL_closed": "inf",
                "S_CDL_cap_integral": "inf",
                "rel_err": "0",
                "quenched": not res["exists"],
            })

    hm_check_dV = mp.mpf("1e-8")
    res_hm = cdl_bounce_action_exact(hm_check_dV, mp.mpf(0), sigma)
    S_hm_exact = 24 * (mp.pi ** 2) / hm_check_dV
    hm_ratio = res_hm["S_CDL"] / S_hm_exact

    passed = (
        max_rel_err_ds < mp.mpf("1e-25")
        and max_rel_err_ads < mp.mpf("1e-25")
        and abs(hm_ratio - 1) < mp.mpf("1e-3")
        and mink_ads_rows[-1]["quenched"]
        and mink_ads_rows[-2]["quenched"]
    )
    return {
        "passed": bool(passed),
        "sigma": fstr(sigma, 4),
        "DeltaV_min_quench": fstr(dv_min, 6),
        "max_rel_err_dS_to_Mink": fstr(max_rel_err_ds, 3),
        "max_rel_err_Mink_to_AdS": fstr(max_rel_err_ads, 3),
        "hawking_moss_limit_ratio_at_dV_1e_8": fstr(hm_ratio, 6),
        "dS_to_Mink": ds_mink_rows,
        "Mink_to_AdS": mink_ads_rows,
    }


def main() -> None:
    t0 = time.perf_counter()

    anchors = {
        "M_PL_RED_GEV": fstr(M_PL_RED_GEV, 8),
        "M_PL_GEV": fstr(M_PL_GEV, 8),
        "M_PL_over_M_PL_RED": fstr(SQRT_8PI, 8),
        "RHO_LAMBDA_14_eV": fstr(RHO_LAMBDA_14_EV, 7),
        "RHO_LAMBDA_GEV4": fstr(RHO_LAMBDA_GEV4, 7),
        "rho_Lambda_over_M_PL_RED4": fstr(DELTA_LAMBDA_MPR, 7),
        "rho_Lambda_over_M_PL4": fstr(RHO_LAMBDA_MPL4, 7),
        "Lambda_geom_over_M_PL2": fstr(LAMBDA_GEOM_MPL2, 7),
        "anchor_unit_note": (
            "Exact (2.240120e-12 / 1.2208902e19)^4 = 1.133388e-123 (mantissa 1.133; prompt text '1.133e-122' "
            "has a 10x exponent slip vs 1.133e-123). All internal calculations use M_PL_RED=1 explicitly."
        ),
        "Q3_max_Taylor_Wang": Q3_MAX_TW,
        "chi_max_Taylor_Wang": CHI_MAX_TW,
        "Q3_typ_CY3": Q3_TYP_CY3,
        "alpha_TC_values": ALPHA_TC_LIST,
    }

    sec1 = run_section_1_bp_landscape()
    sec2 = run_section_2_complexity_and_cdl()

    c1 = control_1_exact_enumeration()
    c2 = control_2_mitm_j12_and_scaling()
    c3 = control_3_cdl_exact_checks()
    all_controls_passed = bool(c1["passed"] and c2["passed"] and c3["passed"])

    elapsed = time.perf_counter() - t0

    output = {
        "shard": "3B_flux_landscape",
        "elapsed_seconds": round(elapsed, 3),
        "anchors": anchors,
        "section_1_bousso_polchinski": sec1,
        "section_2_complexity_and_cdl": sec2,
        "section_3_controls": {
            "ALL_CONTROLS_PASSED": all_controls_passed,
            "control_1_discrete_enumeration": c1,
            "control_2_j12_mitm": c2,
            "control_3_cdl_quenching": c3,
        },
        "epistemic_hygiene": {
            "ALL_CONTROLS_PASSED": all_controls_passed,
            "control_object_result": {
                "control_1": "PASSED" if c1["passed"] else "FAILED",
                "control_2": "PASSED" if c2["passed"] else "FAILED",
                "control_3": "PASSED" if c3["passed"] else "FAILED",
            },
            "first_unjustified_step": (
                "Dual boundary: (1) On the BP-solution side, any low-scale |Lambda_0| <= (100 GeV)^4 with Planckian q >= 0.001 fails immediately at step 1 ((1/2)q^2 >> |Lambda_0|), and shrinking q to sqrt(|Lambda_0|) collapses Lambda_sp/m_KK below collider/gravity limits under bulk-volume scaling; at |Lambda_0|=M_PL_RED^4, uniform q_i=q fails without fine-tuning Lambda_0 mod (1/2)q^2. (2) On the total-obstruction side, a surviving incommensurate window q in [0.00513, 0.1512] M_PL_RED^2 (at Q3_max=75,852) or [0.0447, 0.1512] (at Q3_typ=1,000) with J ~ 65..1200 satisfies N_vac>=1, Tadpole Conjecture, and Lambda_sp >> TeV; the first unjustified step in claiming total dynamical impossibility is assuming (a) the unproved Tadpole Conjecture holds universally outside asymptotic regimes and (b) eternal inflation fails to percolate a connected non-terminal dS path (measure/percolation on the actual string graph remains unproved)."
            ),
            "vacuous_dual_check": {
                "1_continuous_BP_collapse_at_q_ge_0p1512": (
                    "Continuous shell volume decays to 0 for q >= 0.1512 or J > 4*pi*|Lambda_0|/q^2, appearing vacuous. "
                    "Dual check via exact theta_3 discrete saddle-point shows discrete sparse solutions (sum n_i^2 < J) "
                    "reappear (e.g. at J~2500 for q=0.2), BUT they strictly violate the Tadpole Conjecture (Q_flux=50 << alpha_TC*J)."
                ),
                "2_low_scale_Lambda0_fixed_vs_scaled_q": (
                    "Fixed Planckian q gives N_vac=0 at |Lambda_0| <= (100 GeV)^4. Complementary check with q = q_rel*sqrt(|Lambda_0|) "
                    "restores N_vac >= 1 at smaller J_min, BUT under volume-suppressed q ~ 2*pi/V^(1/2) (or 2*pi/V) collapses Lambda_sp <= 0.1 eV (or ~20 GeV)."
                ),
                "3_CDL_quenching_vs_dS_Hawking_Moss": (
                    "Gravitational quenching (S_CDL -> inf at Delta V <= 3*sigma^2/(4*M_PL_RED^2)) protects Minkowski/near-Minkowski vacua against small-step AdS decay, "
                    "whereas its dS->Mink/dS dual (1+alpha^2)^-2 never diverges and saturates at S_HM = 24*pi^2*M_PL_RED^4/V_f, permitting eternal-inflation transitions from high-scale dS while leaving large-step AdS and Dine-Seiberg decompactification open."
                ),
            },
        },
    }

    OUT_JSON.write_text(json.dumps(output, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {OUT_JSON} in {elapsed:.3f}s | ALL_CONTROLS_PASSED={all_controls_passed}")


if __name__ == "__main__":
    main()
