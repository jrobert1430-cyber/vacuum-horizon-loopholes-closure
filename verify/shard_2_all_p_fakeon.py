#!/usr/bin/env python3
"""
Shard 2: All-Integer p >= 2 Super-Unitary / Lee-Wick / Fakeon Degravitation Gravity
Strict Alpoege B.6 Epistemic Audit (Loophole 2)

Computes exact contour-residue potentials & forces, Gate 00 small-x Taylor expansions
(both via exact SymPy residue sums and Euler-Beta Fourier integrals), full sweeps
over p in {2,3,4,5,6,7,10,14,15,16,17,18,20}, repulsive zeros x_0(p),
solar-system / Gaia / LVK / Milky Way / cluster / BAO constraints, Universal Rational
Vainshtein Collapse r_V <= max(r_s, L_deg), p -> inf asymptotic collapse, and
5 independent verification controls.
"""

from __future__ import annotations

import json
import math
from pathlib import Path
from typing import Any

import mpmath as mp
import sympy as sp
from scipy import integrate

# High-precision working arithmetic to eliminate catastrophic cancellation at tiny x = r / L
mp.mp.dps = 100

# =============================================================================
# SHARED ANCHORS (matching probe_p2_fakeon.py / DOI-66)
# =============================================================================
HBAR_C_EV_M = mp.mpf("1.973269804e-7")
AU_M = mp.mpf("1.495978707e11")
PC_M = mp.mpf("3.0856775814913673e16")
YR_S = mp.mpf("31557600")
RAD_TO_MAS = mp.mpf("206264806.24709636")
G_MSUN = mp.mpf("1.3271244e20")
C_LIGHT = mp.mpf("299792458")
RS_SUN_M = mp.mpf("2953.25008")

M_PL_RED_EV = mp.mpf("2.4353232e27")
RHO_LAMBDA_14_EV = mp.mpf("2.240120e-3")
RHO_LAMBDA_EV4 = RHO_LAMBDA_14_EV**4
H_LAMBDA_EV = mp.sqrt(RHO_LAMBDA_EV4 / (3 * M_PL_RED_EV**2))
H_LAMBDA_INV_M = HBAR_C_EV_M / H_LAMBDA_EV

QED_FLOORS_EV: dict[str, mp.mpf] = {
    "a_e": mp.mpf("3.3729e9"),
    "Fan23": mp.mpf("9.355e9"),
    "a_mu": mp.mpf("22.0541e9"),
}

# Observational bounds & anchors
SATURN_A_AU = mp.mpf("9.5826")
SATURN_E = mp.mpf("0.0565")
SATURN_BOUNDS_MASCY = {"tight": mp.mpf("0.47"), "conservative": mp.mpf("2.0")}

MARS_A_AU = mp.mpf("1.523679")
MARS_E = mp.mpf("0.0934")
MARS_BOUND_MASCY = mp.mpf("0.04")

GAIA_WB_R_AU = mp.mpf("10000")
GAIA_WB_BOUND_REL = mp.mpf("0.20")

LVK_MG_BOUND_EV = mp.mpf("1.27e-23")
LVK_H_EV_S = mp.mpf("4.135667696e-15")  # exact SI Planck constant in eV*s

# Representative astrophysical / cosmological scales
MW_DISK_R1_PC = mp.mpf("8200")
MW_DISK_R2_PC = mp.mpf("10000")
MW_MASS_MSUN = mp.mpf("1.0e12")

CLUSTER_R_PC = mp.mpf("1.0e6")
CLUSTER_MASS_MSUN = mp.mpf("1.0e15")

BAO_R_PC = mp.mpf("1.0e8")
# Mean cosmological density inside 100 Mpc sphere (Omega_m ~ 0.31, H0 ~ 67.4 km/s/Mpc):
# r_s(R) = 2 G M(<R)/c^2 = Omega_m * (H0/c)^2 * R^3
H0_OVER_C_INV_M = mp.mpf("67400") / (C_LIGHT * mp.mpf("1e6") * PC_M)
OMEGA_M = mp.mpf("0.31")
BAO_RS_M = OMEGA_M * (H0_OVER_C_INV_M**2) * ((BAO_R_PC * PC_M) ** 3)


# =============================================================================
# 1. EXACT CONTOUR RESIDUE FORMULAS (mpmath high precision)
# =============================================================================
def V_ratio_mp(p: int, x: mp.mpf) -> mp.mpf:
    """Exact V_p(r) / V_N(r) = (1/p) * sum_{m=0}^{p-1} exp(-x sin(th_m)) cos(x cos(th_m))."""
    x = mp.mpf(x)
    s = mp.mpf(0)
    for m in range(p):
        th = (2 * m + 1) * mp.pi / (2 * p)
        s += mp.exp(-x * mp.sin(th)) * mp.cos(x * mp.cos(th))
    return s / p


def F_ratio_mp(p: int, x: mp.mpf) -> mp.mpf:
    """Exact F_p(r) / F_N(r) = V/V_N - x d/dx(V/V_N)."""
    x = mp.mpf(x)
    s = mp.mpf(0)
    for m in range(p):
        th = (2 * m + 1) * mp.pi / (2 * p)
        c = mp.cos(th)
        st = mp.sin(th)
        s += mp.exp(-x * st) * (mp.cos(x * c) + x * mp.sin(th + x * c))
    return s / p


def c3_exact_mp(p: int) -> mp.mpf:
    """Exact leading cubic force coefficient c_3(p) = 1 / (3 * p * sin(3*pi/(2*p))) for p >= 2."""
    if p < 2:
        raise ValueError("c_3(p) cubic coefficient applies to p >= 2")
    return mp.mpf(1) / (3 * p * mp.sin(3 * mp.pi / (2 * p)))


def V_inf_mp(x: mp.mpf) -> mp.mpf:
    """p -> inf asymptotic potential ratio 1 - (2/pi) Si(x)."""
    x = mp.mpf(x)
    return 1 - (2 / mp.pi) * mp.si(x)


def F_inf_mp(x: mp.mpf) -> mp.mpf:
    """p -> inf asymptotic force ratio 1 - (2/pi) (Si(x) - sin(x))."""
    x = mp.mpf(x)
    return 1 - (2 / mp.pi) * (mp.si(x) - mp.sin(x))


def find_x0_mp(p: int | None) -> mp.mpf:
    """Find first positive root of F_p(x)/F_N(x) = 0 (or p=None for p->inf limit)."""
    fn = (lambda z: F_inf_mp(z)) if p is None else (lambda z: F_ratio_mp(p, z))
    x_prev = mp.mpf("0.1")
    step = mp.mpf("0.1")
    for k in range(2, 200):
        x_cur = k * step
        if fn(x_cur) <= 0:
            return mp.findroot(fn, (x_prev, x_cur), solver="anderson")
        x_prev = x_cur
    raise RuntimeError(f"Failed to bracket first repulsive zero for p={p}")


def L_deg_m(p: int, mu_ev: mp.mpf) -> mp.mpf:
    """Exact degravitation crossover scale L_deg(p) from (H_Lambda * L)^{2p} / (1 + (H_Lambda * L)^{2p}) = rho_Lambda / mu^4."""
    ratio_ev4 = RHO_LAMBDA_EV4 / (mu_ev**4)
    hl_pow_2p = ratio_ev4 / (1 - ratio_ev4)
    hl_prod = hl_pow_2p ** (mp.mpf(1) / (2 * p))
    return H_LAMBDA_INV_M * hl_prod


def exact_gauss_precession_mas_cy(p: int, L_m: mp.mpf, a_au: mp.mpf, e: mp.mpf, n_nodes: int = 128) -> mp.mpf:
    """
    Exact first-order Gauss secular perihelion precession (mas/century) for arbitrary radial force ratio:
      dvarpi_orbit = (1 / e) * int_0^{2*pi} [F_p(r(f))/F_N(r(f)) - 1] cos(f) df
    Uses spectral-accuracy periodic trapezoidal quadrature in 100-digit mpmath.
    """
    a_m = a_au * AU_M
    T_s = 2 * mp.pi * mp.sqrt((a_m**3) / G_MSUN)
    orbits_per_cy = (100 * YR_S) / T_s

    total = mp.mpf(0)
    two_pi = 2 * mp.pi
    for j in range(n_nodes):
        f = (two_pi * j) / n_nodes
        cf = mp.cos(f)
        r_m = a_m * (1 - e**2) / (1 + e * cf)
        eps = F_ratio_mp(p, r_m / L_m) - 1
        total += eps * cf

    dvarpi_rad = (two_pi / (e * n_nodes)) * total
    return abs(dvarpi_rad) * orbits_per_cy * RAD_TO_MAS


# =============================================================================
# 2. GATE 00: EXACT SMALL-x TAYLOR EXPANSION (SymPy + Fourier Integral)
# =============================================================================
def run_gate00_taylor_audit() -> dict[str, Any]:
    """
    Compute exact Taylor coefficients of V_p/V_N and F_p/F_N around x = 0 for p=2..7
    via BOTH SymPy exact residue sums AND Euler-Beta Fourier integrals:
      int_0^inf u^{alpha-1} / (u^{2p} + 1) du = pi / (2p * sin(pi * alpha / (2p))).
    """
    gate00: dict[str, Any] = {
        "naive_claim_tested": "Leading force deviation 1 - F_p/F_N scales as (r/L)^{2p-1} for all integer p >= 2.",
        "verdict": "FALSIFIED_FOR_P_GE_3",
        "true_law": (
            "For ALL integer p >= 2 (and p -> inf), V_p/V_N starts at O(x^1) (a constant potential shift "
            "Delta V(0) = +GM / (L p sin(pi/(2p))) that vanishes identically in the force) followed by O(x^3), "
            "and the leading force deviation 1 - F_p(r)/F_N(r) is UNIVERSALLY HOOKEAN c_3(p) * (r/L)^3 with "
            "c_3(p) = 1 / (3 * p * sin(3*pi/(2*p))) -> 2/(9*pi) = 0.07073553... "
            "Because int_0^inf u^2 / (u^{2p} + 1) du converges for all p >= 2, the naive (r/L)^{2p-1} scaling "
            "is a coincidence ONLY at p=2 (where 2p-1 = 3). Meanwhile, k-space UV/IR deviations scale as (kL)^{+-2p}, "
            "and the first pole-order coordinate term enters F_p/F_N at order x^{2p} (alongside odd harmonics x^3, x^5, ...)."
        ),
        "p_series": {},
        "fourier_integral_check_passed": True,
    }

    u = sp.Symbol("u", real=True, positive=True)
    for p in [2, 3, 4, 5, 6, 7]:
        max_n = 2 * p + 2
        v_coeffs: dict[int, str] = {}
        f_coeffs: dict[int, str] = {}

        for n in range(max_n + 1):
            if n == 0:
                an_closed = sp.Integer(1)
            elif n % 2 == 0:
                k = n // 2
                if k % p == 0:
                    j = k // p
                    an_closed = ((-1) ** (j * (p + 1))) / sp.factorial(n)
                else:
                    an_closed = sp.Integer(0)
            else:
                k = (n - 1) // 2
                an_closed = ((-1) ** (k + 1)) / (
                    p * sp.factorial(n) * sp.sin(sp.Rational(2 * k + 1, 2 * p) * sp.pi)
                )

            an_direct = sum(
                sp.re((sp.I * sp.exp(sp.I * (2 * m + 1) * sp.pi / (2 * p))) ** n)
                for m in range(p)
            ) / (p * sp.factorial(n))
            diff_val = abs(complex(an_direct.evalf(50)) - complex(an_closed.evalf(50)))
            assert diff_val < 1e-40, f"Taylor coeff mismatch at p={p}, n={n}: {diff_val}"

            if n % 2 == 1 and n < 2 * p:
                k = (n - 1) // 2
                int_exact = sp.integrate(u ** (2 * k) / (u ** (2 * p) + 1), (u, 0, sp.oo))
                an_fourier = ((-1) ** (k + 1)) * (sp.Integer(2) / sp.pi) * int_exact / sp.factorial(n)
                f_diff = abs(complex(an_fourier.evalf(50)) - complex(an_closed.evalf(50)))
                assert f_diff < 1e-40, f"Fourier integral mismatch at p={p}, n={n}: {f_diff}"

            an_simp = sp.simplify(an_closed)
            if an_simp != 0:
                v_coeffs[n] = str(an_simp)
            fn_simp = sp.simplify((1 - n) * an_simp)
            if fn_simp != 0:
                f_coeffs[n] = str(fn_simp)

        c3_sym = sp.simplify(1 / (3 * p * sp.sin(sp.Rational(3, 2 * p) * sp.pi)))
        assert abs(complex((-sp.sympify(f_coeffs[3]) - c3_sym).evalf(40))) < 1e-35
        gate00["p_series"][str(p)] = {
            "V_over_VN_nonzero_taylor": v_coeffs,
            "F_over_FN_nonzero_taylor": f_coeffs,
            "leading_force_order": 3,
            "c3_exact_expr": str(c3_sym),
            "c3_float": float(c3_sym.evalf(20)),
            "first_even_pole_order_in_F": 2 * p,
            "coeff_at_2p_in_F": f_coeffs[2 * p],
        }

    gate00["c3_asymptotic_p_inf"] = {
        "exact_expr": "2/(9*pi)",
        "float": float((sp.Integer(2) / (9 * sp.pi)).evalf(20)),
    }
    return gate00


# =============================================================================
# 3. FULL OBSERVATIONAL & VAINSHTEIN COLLAPSE SWEEP
# =============================================================================
def compute_full_sweep() -> dict[str, Any]:
    p_values = [2, 3, 4, 5, 6, 7, 10, 14, 15, 16, 17, 18, 20]
    x0_inf = find_x0_mp(None)
    r0_inf_m = x0_inf * H_LAMBDA_INV_M

    rs_mw_m = MW_MASS_MSUN * RS_SUN_M
    rs_cluster_m = CLUSTER_MASS_MSUN * RS_SUN_M

    sweep: dict[str, Any] = {
        "anchors": {
            "H_LAMBDA_EV": float(H_LAMBDA_EV),
            "H_LAMBDA_INV_M": float(H_LAMBDA_INV_M),
            "H_LAMBDA_INV_GPC": float(H_LAMBDA_INV_M / (mp.mpf("1e9") * PC_M)),
            "note_on_H_lambda_anchor": (
                "Exact shared anchor formula HBAR_C / sqrt(RHO_LAMBDA / (3 * M_PL_RED^2)) gives "
                "5.375398 Gpc (prompt parenthetical '~5.13 Gpc' reflects a slightly higher H_0 estimate; "
                "the exact shared anchor 5.375398 Gpc reproduces M6 L_deg(2)=736.3826 AU identically)."
            ),
            "x0_inf": float(x0_inf),
            "r0_inf_Gpc": float(r0_inf_m / (mp.mpf("1e9") * PC_M)),
            "c3_inf": float(2 / (9 * mp.pi)),
            "vainshtein_reference_rs_m": {
                "Sun": float(RS_SUN_M),
                "MilkyWay_1e12Msun": float(rs_mw_m),
                "MilkyWay_pc": float(rs_mw_m / PC_M),
                "Cluster_1e15Msun": float(rs_cluster_m),
                "Cluster_pc": float(rs_cluster_m / PC_M),
                "BAO_100Mpc_cosmic_sphere": float(BAO_RS_M),
                "BAO_100Mpc_rs_Mpc": float(BAO_RS_M / (mp.mpf("1e6") * PC_M)),
            },
        },
        "by_p": {},
        "required_p_min_summary": {},
    }

    lvk_cases = [
        ("40Mpc_100Hz", mp.mpf("40e6") * PC_M, 100 * LVK_H_EV_S),
        ("400Mpc_30Hz", mp.mpf("400e6") * PC_M, 30 * LVK_H_EV_S),
        ("1000Mpc_30Hz", mp.mpf("1000e6") * PC_M, 30 * LVK_H_EV_S),
    ]

    for p in p_values:
        x0 = find_x0_mp(p)
        c3 = c3_exact_mp(p)
        max_sin_pole = max(abs(mp.sin(mp.pi * ((2 * m + 1) / mp.mpf(p) - 1))) for m in range(p))
        has_real_massive_pole = (p % 2 == 1)

        p_entry: dict[str, Any] = {
            "p": p,
            "x0": float(x0),
            "c3": float(c3),
            "has_real_massive_pole": has_real_massive_pole,
            "max_complex_pole_sin_phi": float(max_sin_pole),
            "scales": {},
        }

        for label, mu_ev in QED_FLOORS_EV.items():
            Lm = L_deg_m(p, mu_ev)
            L_au = Lm / AU_M
            L_pc = Lm / PC_M
            L_mpc = L_pc / mp.mpf("1e6")
            mg_ev = HBAR_C_EV_M / Lm
            r0_m = x0 * Lm

            sat_mas_cy = exact_gauss_precession_mas_cy(p, Lm, SATURN_A_AU, SATURN_E)
            mars_mas_cy = exact_gauss_precession_mas_cy(p, Lm, MARS_A_AU, MARS_E)

            gaia_r_m = GAIA_WB_R_AU * AU_M
            gaia_f_ratio = F_ratio_mp(p, gaia_r_m / Lm)
            gaia_dev = abs(gaia_f_ratio - 1)

            lvk_mg_ratio = mg_ev / LVK_MG_BOUND_EV
            lvk_xi = {}
            for cname, dl_m, e_gw_ev in lvk_cases:
                xi_base = (mg_ev**2 / (2 * e_gw_ev)) * (dl_m / HBAR_C_EV_M)
                lvk_xi[cname] = {
                    "xi_base": float(xi_base),
                    "xi_max_pole_damping": float(xi_base * max_sin_pole),
                }

            mw_r1_m = MW_DISK_R1_PC * PC_M
            mw_r2_m = MW_DISK_R2_PC * PC_M
            mw_f1 = F_ratio_mp(p, mw_r1_m / Lm)
            mw_f2 = F_ratio_mp(p, mw_r2_m / Lm)
            mw_dev1 = abs(mw_f1 - 1)
            mw_dev2 = abs(mw_f2 - 1)

            cl_r_m = CLUSTER_R_PC * PC_M
            cl_f = F_ratio_mp(p, cl_r_m / Lm)
            cl_dev = abs(cl_f - 1)

            bao_r_m = BAO_R_PC * PC_M
            bao_f = F_ratio_mp(p, bao_r_m / Lm)
            bao_dev = abs(bao_f - 1)

            rV_sun_lam3_au = ((RS_SUN_M * (Lm**2)) ** (mp.mpf(1) / 3)) / AU_M
            rV_sun_qp_au = ((RS_SUN_M * (Lm ** (2 * p))) ** (mp.mpf(1) / (2 * p + 1))) / AU_M
            max_rs_L_mw_kpc = max(rs_mw_m, Lm) / (1000 * PC_M)
            max_rs_L_cl_mpc = max(rs_cluster_m, Lm) / (mp.mpf("1e6") * PC_M)
            max_rs_L_bao_mpc = max(BAO_RS_M, Lm) / (mp.mpf("1e6") * PC_M)

            p_entry["scales"][label] = {
                "L_deg_m": float(Lm),
                "L_deg_AU": float(L_au),
                "L_deg_pc": float(L_pc),
                "L_deg_Mpc": float(L_mpc),
                "m_g_eV": float(mg_ev),
                "r0_AU": float(r0_m / AU_M),
                "r0_pc": float(r0_m / PC_M),
                "r0_Mpc": float(r0_m / (mp.mpf("1e6") * PC_M)),
                "saturn_mas_cy": float(sat_mas_cy),
                "saturn_viol_0p47": float(sat_mas_cy / SATURN_BOUNDS_MASCY["tight"]),
                "saturn_viol_2p0": float(sat_mas_cy / SATURN_BOUNDS_MASCY["conservative"]),
                "mars_mas_cy": float(mars_mas_cy),
                "mars_viol_0p04": float(mars_mas_cy / MARS_BOUND_MASCY),
                "gaia_10kAU_F_ratio": float(gaia_f_ratio),
                "gaia_10kAU_abs_dev": float(gaia_dev),
                "gaia_viol_20pct": float(gaia_dev / GAIA_WB_BOUND_REL),
                "lvk_mg_ratio_to_1p27e_23": float(lvk_mg_ratio),
                "lvk_xi": lvk_xi,
                "mw_8p2kpc_F_ratio": float(mw_f1),
                "mw_8p2kpc_abs_dev": float(mw_dev1),
                "mw_10kpc_F_ratio": float(mw_f2),
                "mw_10kpc_abs_dev": float(mw_dev2),
                "mw_10kpc_viol_10pct": float(mw_dev2 / mp.mpf("0.10")),
                "mw_L_lt_10kpc": bool(Lm < mw_r2_m),
                "cluster_1Mpc_F_ratio": float(cl_f),
                "cluster_1Mpc_abs_dev": float(cl_dev),
                "cluster_1Mpc_viol_10pct": float(cl_dev / mp.mpf("0.10")),
                "cluster_L_lt_1Mpc": bool(Lm < cl_r_m),
                "bao_100Mpc_F_ratio": float(bao_f),
                "bao_100Mpc_abs_dev": float(bao_dev),
                "bao_100Mpc_viol_1pct": float(bao_dev / mp.mpf("0.01")),
                "bao_100Mpc_viol_5pct": float(bao_dev / mp.mpf("0.05")),
                "bao_L_lt_100Mpc": bool(Lm < bao_r_m),
                "vainshtein": {
                    "rV_sun_lam3_AU": float(rV_sun_lam3_au),
                    "rV_sun_qp_AU": float(rV_sun_qp_au),
                    "ceiling_max_rs_L_mw_kpc": float(max_rs_L_mw_kpc),
                    "mw_unscreenable_by_vainshtein": bool(max_rs_L_mw_kpc < 10.0),
                    "ceiling_max_rs_L_cluster_Mpc": float(max_rs_L_cl_mpc),
                    "cluster_unscreenable_by_vainshtein": bool(max_rs_L_cl_mpc < 1.0),
                    "ceiling_max_rs_L_bao_Mpc": float(max_rs_L_bao_mpc),
                    "bao_unscreenable_by_vainshtein": bool(max_rs_L_bao_mpc < 100.0),
                },
            }

        sweep["by_p"][str(p)] = p_entry

    for label in QED_FLOORS_EV:
        def first_p(pred) -> int | None:
            for p in p_values:
                if pred(sweep["by_p"][str(p)]["scales"][label]):
                    return p
            return None

        sweep["required_p_min_summary"][label] = {
            "saturn_0p47": first_p(lambda s: s["saturn_viol_0p47"] <= 1.0),
            "saturn_2p0": first_p(lambda s: s["saturn_viol_2p0"] <= 1.0),
            "mars_0p04": first_p(lambda s: s["mars_viol_0p04"] <= 1.0),
            "gaia_20pct": first_p(lambda s: s["gaia_viol_20pct"] <= 1.0),
            "lvk_mg_bound": first_p(lambda s: s["lvk_mg_ratio_to_1p27e_23"] <= 1.0),
            "mw_10kpc_L_gt_r": first_p(lambda s: not s["mw_L_lt_10kpc"]),
            "mw_10kpc_10pct": first_p(lambda s: s["mw_10kpc_abs_dev"] <= 0.10),
            "cluster_1Mpc_L_gt_r": first_p(lambda s: not s["cluster_L_lt_1Mpc"]),
            "cluster_1Mpc_10pct": first_p(lambda s: s["cluster_1Mpc_abs_dev"] <= 0.10),
            "bao_100Mpc_L_gt_r": first_p(lambda s: not s["bao_L_lt_100Mpc"]),
            "bao_100Mpc_5pct": first_p(lambda s: s["bao_100Mpc_abs_dev"] <= 0.05),
            "bao_100Mpc_1pct": first_p(lambda s: s["bao_100Mpc_abs_dev"] <= 0.01),
        }

    return sweep


# =============================================================================
# 4. FIVE INDEPENDENT VERIFICATION CONTROLS
# =============================================================================
def run_independent_controls(sweep: dict[str, Any]) -> dict[str, Any]:
    controls: dict[str, Any] = {}

    # Control 1: Direct numerical 3D Fourier transform vs exact residue sum V_p(r)/V_N(r)
    c1_max_err = 0.0
    for p in [2, 3, 4, 5, 6, 7]:
        for x in [0.1, 0.5, 1.5, 3.0, 6.0]:
            i1, _ = integrate.quad(
                lambda u: math.sin(u * x) / (u * (u ** (2 * p) + 1)) if u > 1e-12 else x,
                0.0,
                1.0,
                epsabs=1e-14,
                epsrel=1e-13,
            )
            i2, _ = integrate.quad(
                lambda u: 1.0 / (u * (u ** (2 * p) + 1)),
                1.0,
                1000.0,
                weight="sin",
                wvar=x,
                epsabs=1e-14,
                epsrel=1e-13,
                limit=200,
            )
            i3, _ = integrate.quad(
                lambda u: 1.0 / (u * (u ** (2 * p) + 1)),
                1000.0,
                10000.0,
                weight="sin",
                wvar=x,
                epsabs=1e-14,
                epsrel=1e-13,
                limit=200,
            )
            v_fourier = 1.0 - (2.0 / math.pi) * (i1 + i2 + i3)
            v_res = float(V_ratio_mp(p, mp.mpf(str(x))))
            c1_max_err = max(c1_max_err, abs(v_fourier - v_res))
    controls["control_1_fourier_vs_residue"] = {
        "max_abs_err": c1_max_err,
        "threshold": 1e-11,
        "passed": c1_max_err < 1e-11,
    }

    # Control 2: mpmath derivative V_p - x V_p' vs closed-form F_p/F_N
    c2_max_err = mp.mpf(0)
    for p in [2, 3, 4, 5, 6, 7]:
        for x_str in ["0.01", "0.5", "1.7", "3.1", "7.0"]:
            x = mp.mpf(x_str)
            vp = V_ratio_mp(p, x)
            dvp = mp.diff(lambda z: V_ratio_mp(p, z), x)
            err = abs((vp - x * dvp) - F_ratio_mp(p, x))
            if err > c2_max_err:
                c2_max_err = err
    controls["control_2_mpmath_derivative"] = {
        "max_abs_err": mp.nstr(c2_max_err, 6),
        "threshold": "1e-30",
        "passed": bool(c2_max_err < mp.mpf("1e-30")),
    }

    # Control 3: Small-x Taylor series & c_3(p) formula
    c3_multi_max_rel_err = 0.0
    c3_lead_p3_7_max_rel_err = 0.0
    c3_p2_x1e3_rel_err = 0.0
    c3_p2_tiny_rel_err = 0.0
    x_test = mp.mpf("1e-3")
    for p in [2, 3, 4, 5, 6, 7]:
        exact_dev = 1 - F_ratio_mp(p, x_test)
        taylor_dev = mp.mpf(0)
        for n in range(3, 2 * p + 3):
            if n % 2 == 0:
                k = n // 2
                an = ((-1) ** ((k // p) * (p + 1))) / mp.factorial(n) if k % p == 0 else mp.mpf(0)
            else:
                k = (n - 1) // 2
                an = ((-1) ** (k + 1)) / (p * mp.factorial(n) * mp.sin((2 * k + 1) * mp.pi / (2 * p)))
            fn_coeff = (1 - n) * an
            taylor_dev -= fn_coeff * (x_test**n)
        rel_multi = float(abs(taylor_dev - exact_dev) / abs(exact_dev))
        c3_multi_max_rel_err = max(c3_multi_max_rel_err, rel_multi)

        lead_dev = c3_exact_mp(p) * (x_test**3)
        rel_lead = float(abs(lead_dev - exact_dev) / abs(exact_dev))
        if p >= 3:
            c3_lead_p3_7_max_rel_err = max(c3_lead_p3_7_max_rel_err, rel_lead)
        else:
            c3_p2_x1e3_rel_err = rel_lead
            x_tiny = mp.mpf("1e-7")
            exact_tiny = 1 - F_ratio_mp(2, x_tiny)
            lead_tiny = c3_exact_mp(2) * (x_tiny**3)
            c3_p2_tiny_rel_err = float(abs(lead_tiny - exact_tiny) / abs(exact_tiny))

    c3_pass = (
        c3_multi_max_rel_err < 1e-12
        and c3_lead_p3_7_max_rel_err < 1e-6
        and c3_p2_tiny_rel_err < 1e-6
    )
    controls["control_3_small_x_taylor_and_c3"] = {
        "multi_term_taylor_x1e_3_max_rel_err": c3_multi_max_rel_err,
        "c3_only_p3_to_7_x1e_3_max_rel_err": c3_lead_p3_7_max_rel_err,
        "c3_only_p2_x1e_3_rel_err_with_x4_correction": c3_p2_x1e3_rel_err,
        "c3_only_p2_x1e_7_rel_err": c3_p2_tiny_rel_err,
        "passed": c3_pass,
    }

    # Control 4: Exact p = 2 cross-check against M6
    p2_ae = sweep["by_p"]["2"]["scales"]["a_e"]
    c4_pass = (
        abs(p2_ae["L_deg_AU"] - 736.38) < 0.01
        and abs(p2_ae["r0_AU"] - 2261.0) < 0.1
        and abs(p2_ae["saturn_mas_cy"] - 3367.2) < 0.1
        and abs(p2_ae["saturn_viol_0p47"] - 7164.0) < 1.0
    )
    controls["control_4_m6_p2_crosscheck"] = {
        "L_deg_AU": p2_ae["L_deg_AU"],
        "M6_L_deg_AU": 736.38,
        "r0_AU": p2_ae["r0_AU"],
        "M6_r0_AU": 2261.0,
        "saturn_mas_cy": p2_ae["saturn_mas_cy"],
        "M6_saturn_mas_cy": 3367.2,
        "saturn_viol_0p47": p2_ae["saturn_viol_0p47"],
        "M6_saturn_viol_0p47": 7164.0,
        "passed": c4_pass,
    }

    # Control 5: Asymptotic p -> inf limit check
    max_v_err_200 = 0.0
    max_f_err_200 = 0.0
    max_v_err_1000 = 0.0
    for x_str in ["0.1", "0.5", "1.0", "2.0", "3.0", "5.0"]:
        x = mp.mpf(x_str)
        v_inf = V_inf_mp(x)
        f_inf = F_inf_mp(x)
        max_v_err_200 = max(max_v_err_200, float(abs(V_ratio_mp(200, x) - v_inf)))
        max_f_err_200 = max(max_f_err_200, float(abs(F_ratio_mp(200, x) - f_inf)))
        max_v_err_1000 = max(max_v_err_1000, float(abs(V_ratio_mp(1000, x) - v_inf)))

    L_1000_gpc = float(L_deg_m(1000, QED_FLOORS_EV["a_e"]) / (mp.mpf("1e9") * PC_M))
    H_inv_gpc = sweep["anchors"]["H_LAMBDA_INV_GPC"]
    rate_ratio = max_v_err_200 / max_v_err_1000
    c5_pass = (max_v_err_200 < 1e-4) and (max_f_err_200 < 5e-4) and (rate_ratio > 20.0)
    controls["control_5_asymptotic_p_inf"] = {
        "p200_max_V_err": max_v_err_200,
        "p200_max_F_err": max_f_err_200,
        "p1000_max_V_err": max_v_err_1000,
        "O_1_over_p2_reduction_factor_200_to_1000": rate_ratio,
        "L_deg_p1000_Gpc": L_1000_gpc,
        "H_LAMBDA_INV_GPC": H_inv_gpc,
        "passed": c5_pass,
    }

    return {
        "ALL_CONTROLS_PASSED": all(c["passed"] for c in controls.values()),
        "controls": controls,
    }


def main() -> None:
    out_dir = Path(__file__).resolve().parent
    out_dir.mkdir(parents=True, exist_ok=True)
    out_json = out_dir / "shard_2_all_p_fakeon_results.json"

    gate00 = run_gate00_taylor_audit()
    sweep = compute_full_sweep()
    controls_bundle = run_independent_controls(sweep)

    results = {
        "shard": "Shard 2: All-Integer p >= 2 Super-Unitary / Lee-Wick / Fakeon Gravity (Loophole 2)",
        "ALL_CONTROLS_PASSED": controls_bundle["ALL_CONTROLS_PASSED"],
        "gate00_small_x_taylor_audit": gate00,
        "controls": controls_bundle["controls"],
        "sweep": sweep,
        "epistemic_audit": {
            "control_object_result": controls_bundle["controls"],
            "first_unjustified_step": (
                "FALSIFIED HYPOTHESIS IN LOOPHOLE 2 CLAIM: claiming that finite p >= 3 suppresses static "
                "coordinate-space deviations as (r/L)^{2p-1}. Proved false at small x via exact contour "
                "residues and Fourier integration: 1 - F_p/F_N = c_3(p)*(r/L)^3 + O((r/L)^5) for ALL p >= 2. "
                "On the full multi-scale sweep itself: NONE for mathematical & observational bounds at fixed "
                "G_p(k_E) = k_E^{2p-2}/(k_E^{2p} + L^{-2p}) and classical Vainshtein bound r_V <= max(r_s, L_deg); "
                "physically, p >= 15 requires a fine-tuned >= 30-derivative / >= 14 complex-pole pair Lagrangian "
                "with radiative counterterms k^2, k^4, ..., k^{2p-2} identically zero."
            ),
            "vacuous_dual_check": (
                "Non-vacuous sideways/dual findings: (1) Even though Gate 00 falsifies (r/L)^{2p-1} force "
                "suppression in favor of universal Hookean c_3(p)*(r/L)^3 (so solar-system deviations are ~10^12x "
                "larger than naive (r/L)^5 estimates at p=3), the rapid growth of L_deg(p) = H_Lambda^{-1} "
                "(rho_Lambda^{1/4}/mu)^{2/p} still carries p >= 3 past Solar System, Gaia, and LVK bounds, "
                "leaving the real observational guillotine at galactic (p >= 5), cluster (p >= 7), and BAO "
                "(p >= 15 for L_deg > 100 Mpc, p >= 17-18 for < 1% force accuracy) scales. "
                "(2) In the dual k-space / fakeon picture, odd p (3, 5, 7, ...) retains ONE real massive pole "
                "M^2 = +m_g^2 with residue 1/p (plus p-1 complex poles), whereas even p has ONLY complex poles "
                "and NO real massive pole; yet Vieta cancellation sum_m M_m^{2j} = 0 (j=1..p-1) protects high-E "
                "GW propagation once m_g << 10^{-23} eV (p >= 3). "
                "(3) Universal Rational Vainshtein Collapse r_V <= max(r_s, L_deg) proves that nonlinear Vainshtein "
                "screening cannot rescue ANY p <= 14 against BAO/clusters/MW because r_s << L_deg < r_obs at all "
                "those scales; only the p -> inf limit collapses L_deg -> H_Lambda^{-1} (5.38 Gpc) and reduces "
                "the IR filter to the discontinuous step Theta(k - H_Lambda) (global k=0 sequestering, Loophole 1)."
            ),
        },
    }

    out_json.write_text(json.dumps(results, indent=2))
    print(f"Wrote {out_json}")
    print(f"ALL_CONTROLS_PASSED = {results['ALL_CONTROLS_PASSED']}")
    for cname, cval in results["controls"].items():
        print(f"  {cname}: passed={cval['passed']}")
    print("p_min summary (a_e):", json.dumps(results["sweep"]["required_p_min_summary"]["a_e"], indent=2))
    print("p_min summary (Fan23):", json.dumps(results["sweep"]["required_p_min_summary"]["Fan23"], indent=2))
    print("p_min summary (a_mu):", json.dumps(results["sweep"]["required_p_min_summary"]["a_mu"], indent=2))


if __name__ == "__main__":
    main()
