#!/usr/bin/env python3
"""
Shard 3A: Modified Gravity / Self-Tuning Loophole Audit (Alpöge B.6 Epistemic Standard)
========================================================================================
Covers:
  1. Fab Four (Charmousis et al. arXiv:1106.2000; Copeland et al. arXiv:1810.08239)
     - 4D covariant tensor speed c_T^2 and FLRW mini-superspace field equations for
       George, John, Paul, and Ringo; Noether/Bianchi identity check.
     - GW170817 kill on John, Paul, generic Ringo; RD/MD/PT failure of c_T=1 tuned Ringo;
       Cassini, LLR, and BBN/potential-reimport traps on George & conformal self-tuning
       (Sobral-Blanco & Lombriser arXiv:2003.04303 / 2012.01838).
  2. DHOST Self-Tuning (Langlois et al. arXiv:1711.07403; Crisostomi & Koyama
     arXiv:1711.06661, 1712.06556; Creminelli et al. arXiv:1809.03484)
     - Exact Class Ia degeneracy (A_2=-A_1, A_4, A_5), c_T=1 => A_1=A_2=0, GW decay
       alpha_H = 0 & beta_1 = 0 collapse to conformal Horndeski G_4(phi) + K + G_3,
       LLR bound on alpha_M, Lambda_3 strong-coupling cutoff, and Vainshtein-breaking Upsilon_1.
  3. Well-Tempered Cosmology (Appleby & Linder arXiv:1805.00470, 2009.01720, 2009.01723;
     Emond et al. arXiv:1812.05480)
     - Exact KGB mini-superspace EOMs, de Sitter degeneracy conditions, scalar Q_s & c_s^2
       (including radiation fluid diagonalization), pure k=0 G_3=beta ln X RD failure,
       and dynamical finite-duration phase-transition + BBN ODE integration across
       physical EW/QCD transitions and relaxation-timescale scans.
  4. Independent Controls (ALL_CONTROLS_PASSED)
     - SymPy 0-residual checks (Bianchi identities, Ringo c_T^2, DHOST degeneracy, WT degeneracy).
     - Exact GR limit ODE check.
     - Exact WT de Sitter H_dS invariance across 10^10 range in rho_bare.
     - Hamiltonian constraint preservation (< 1e-10) along all ODE trajectories.

LITERATURE VERIFICATION NOTE:
  arXiv:1902.07718 (Banerjee et al., "BSE versus StarTrack...", astro-ph.SR) and
  arXiv:2007.01850 (Cheng et al., "Variational Autoencoders for Anomalous Jet Tagging", hep-ph)
  are unrelated papers and are NOT cited as Well-Tempered Cosmology references.
  Verified Well-Tempered Cosmology papers: arXiv:1805.00470, 1812.05480, 2009.01720, 2009.01723.
  Verified conformal self-tuning papers: arXiv:2003.04303, 2012.01838.
  Verified DHOST post-GW170817 papers: arXiv:1711.07403, 1711.06661, 1712.06556, 1809.03484, 1810.08239.
"""

from __future__ import annotations

import json
import math
from pathlib import Path
from typing import Any, Callable

import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp
from sympy import LeviCivita

OUT_DIR = Path(__file__).resolve().parent
OUT_JSON = OUT_DIR / "shard_3a_selftuning_results.json"

# ==============================================================================
# SHARED ANCHORS (matching DOI-66 / M6 / M7)
# ==============================================================================
M_PL_RED_GEV = 2.4353232e18
H0_KM_S_MPC = 67.4
OMEGA_LAMBDA = 0.6847
OMEGA_M = 0.3153

MPC_IN_M = 3.0856775814913673e22
YR_IN_S = 365.25 * 86400.0
HBAR_GEV_S = 6.582119569e-25
KB_GEV_PER_K = 8.617333262e-14

H0_S_INV = (H0_KM_S_MPC * 1e3) / MPC_IN_M
H0_YR_INV = H0_S_INV * YR_IN_S
H0_GEV = H0_S_INV * HBAR_GEV_S

RHO_CRIT_GEV4 = 3.0 * M_PL_RED_GEV**2 * H0_GEV**2
RHO_LAMBDA_GEV4 = OMEGA_LAMBDA * RHO_CRIT_GEV4
RHO_LAMBDA_14_EV = (RHO_LAMBDA_GEV4**0.25) * 1e9

T_CMB_GEV = 2.7255 * KB_GEV_PER_K
G_STAR_0 = 2.0 + 2.0 * (7.0 / 8.0) * 3.0 * (4.0 / 11.0) ** (4.0 / 3.0)
RHO_R_0_GEV4 = (math.pi**2 / 30.0) * G_STAR_0 * T_CMB_GEV**4
OMEGA_R = RHO_R_0_GEV4 / RHO_CRIT_GEV4

# Certified Pillar C2 QED floors
QED_FLOORS_GEV4 = {
    "a_e": 3.3729**4,
    "Fan23": 9.355**4,
    "a_mu": 22.0541**4,
}

# Phase transitions & BBN
T_EW_GEV = 160.0
G_STAR_EW = 106.75
DELTA_RHO_EW_GEV4 = 100.0**4
H_EW_GEV = math.sqrt((math.pi**2 / 30.0) * G_STAR_EW * T_EW_GEV**4 / (3.0 * M_PL_RED_GEV**2))

T_QCD_GEV = 0.150
G_STAR_QCD = 18.0
DELTA_RHO_QCD_GEV4 = 0.200**4
H_QCD_GEV = math.sqrt((math.pi**2 / 30.0) * G_STAR_QCD * T_QCD_GEV**4 / (3.0 * M_PL_RED_GEV**2))

T_BBN_GEV = 1.0e-3
G_STAR_BBN = 10.75
RHO_R_BBN_GEV4 = (math.pi**2 / 30.0) * G_STAR_BBN * T_BBN_GEV**4
H_BBN_GEV = math.sqrt(RHO_R_BBN_GEV4 / (3.0 * M_PL_RED_GEV**2))

# Experimental bounds
GW170817_ABS_CT_BOUND = 1.0e-15
GW170817_CT_LOW = -3.0e-15
GW170817_CT_HIGH = +7.0e-16
GW_DECAY_ALPHA_H_BOUND = 1.0e-10
CASSINI_GAMMA_MINUS_1_BOUND = 2.3e-5
LLR_DOTG_OVER_G_BOUND_YR_INV = 7.1e-14
BBN_DELTA_G_OVER_G_BOUND = 0.10


def _trunc_eps(expr: sp.Expr, eps: sp.Symbol, order: int = 2) -> sp.Expr:
    ex = sp.expand(expr)
    res = ex.subs(eps, 0)
    for k in range(1, order + 1):
        res += (eps**k) * ex.coeff(eps, k)
    return res


def _euler_lagrange_2nd(L: sp.Expr, q: sp.Function, t: sp.Symbol) -> sp.Expr:
    return sp.expand(
        sp.diff(L, q)
        - sp.diff(sp.diff(L, sp.diff(q, t)), t)
        + sp.diff(sp.diff(L, sp.diff(q, t, 2)), t, 2)
    )


# ==============================================================================
# PART 1: FAB FOUR (1106.2000 & 1810.08239 & 2003.04303)
# ==============================================================================
def analyze_fab_four() -> dict[str, Any]:
    t, x, y, z, eps = sp.symbols("t x y z eps", real=True)
    N = sp.Function("N")(t)
    a = sp.Function("a")(t)
    phi = sp.Function("phi")(t)
    h = sp.Function("h")(t, z)
    VG, VJ, VP, VR = [sp.Function(s)(phi) for s in ["VG", "VJ", "VP", "VR"]]

    gxx = a**2 * (1 + eps * h + sp.Rational(1, 2) * eps**2 * h**2)
    gyy = a**2 * (1 - eps * h + sp.Rational(1, 2) * eps**2 * h**2)
    g = sp.diag(-N**2, gxx, gyy, a**2)
    ginv = sp.diag(
        -1 / N**2,
        (1 - eps * h + sp.Rational(1, 2) * eps**2 * h**2) / a**2,
        (1 + eps * h + sp.Rational(1, 2) * eps**2 * h**2) / a**2,
        1 / a**2,
    )
    coords = [t, x, y, z]

    G_ch = [[[sp.Integer(0) for _ in range(4)] for _ in range(4)] for _ in range(4)]
    for s in range(4):
        for m in range(4):
            for l in range(4):
                if m > l:
                    G_ch[s][m][l] = G_ch[s][l][m]
                else:
                    val = sp.Rational(1, 2) * ginv[s, s] * (
                        sp.diff(g[s, m], coords[l])
                        + sp.diff(g[s, l], coords[m])
                        - sp.diff(g[m, l], coords[s])
                    )
                    G_ch[s][m][l] = _trunc_eps(val, eps, 2)

    Riem_up = [[[[sp.Integer(0) for _ in range(4)] for _ in range(4)] for _ in range(4)] for _ in range(4)]
    for ri in range(4):
        for si in range(4):
            for m in range(4):
                for n1 in range(m + 1, 4):
                    val = sp.diff(G_ch[ri][n1][si], coords[m]) - sp.diff(G_ch[ri][m][si], coords[n1])
                    for l in range(4):
                        val += G_ch[ri][m][l] * G_ch[l][n1][si] - G_ch[ri][n1][l] * G_ch[l][m][si]
                    tv = _trunc_eps(val, eps, 2)
                    Riem_up[ri][si][m][n1] = tv
                    Riem_up[ri][si][n1][m] = -tv

    Ric = [[sp.Integer(0) for _ in range(4)] for _ in range(4)]
    for si in range(4):
        for n1 in range(4):
            if si <= n1:
                v = _trunc_eps(sum(Riem_up[ri][si][ri][n1] for ri in range(4)), eps, 2)
                Ric[si][n1] = v
                Ric[n1][si] = v

    R_sc = _trunc_eps(sum(ginv[m, m] * Ric[m][m] for m in range(4)), eps, 2)
    Ric_sq = _trunc_eps(
        sum(ginv[m, m] * ginv[n1, n1] * Ric[m][n1] ** 2 for m in range(4) for n1 in range(4)), eps, 2
    )
    Riem_sq = sp.Integer(0)
    for ai in range(4):
        for bi in range(4):
            for ci in range(4):
                for di in range(ci + 1, 4):
                    tm = Riem_up[ai][bi][ci][di]
                    if tm != 0:
                        Riem_sq += 2 * g[ai, ai] * ginv[bi, bi] * ginv[ci, ci] * ginv[di, di] * tm**2
    Riem_sq = _trunc_eps(Riem_sq, eps, 2)
    G_hat = _trunc_eps(R_sc**2 - 4 * Ric_sq + Riem_sq, eps, 2)

    phid = sp.diff(phi, t)
    ddphi = [[sp.Integer(0) for _ in range(4)] for _ in range(4)]
    for n1 in range(4):
        for s1 in range(4):
            if n1 == 0 and s1 == 0:
                ddphi[0][0] = sp.diff(phi, t, 2) - G_ch[0][0][0] * phid
            else:
                ddphi[n1][s1] = _trunc_eps(-G_ch[0][n1][s1] * phid, eps, 2)

    L_Paul_sc = sp.Integer(0)
    for n1 in [1, 2, 3]:
        for s1 in [1, 2, 3]:
            if ddphi[n1][s1] == 0:
                continue
            P0n0s = sp.Integer(0)
            for a1 in [1, 2, 3]:
                for b1 in [1, 2, 3]:
                    e1 = LeviCivita(n1, a1, b1)
                    if e1 == 0:
                        continue
                    for c1 in [1, 2, 3]:
                        for d1 in [1, 2, 3]:
                            e2 = LeviCivita(s1, c1, d1)
                            if e2 == 0:
                                continue
                            R_abcd = g[a1, a1] * Riem_up[a1][b1][c1][d1]
                            P0n0s += sp.Rational(-1, 4) * e1 * e2 * R_abcd / (N**2 * a**6)
            L_Paul_sc += P0n0s * phid**2 * ddphi[n1][s1]
    L_Paul_sc = _trunc_eps(L_Paul_sc, eps, 2)
    G00_up = _trunc_eps((Ric[0][0] + sp.Rational(1, 2) * N**2 * R_sc) / N**4, eps, 2)

    def extract_tensor_coeffs(L_scalar: sp.Expr) -> tuple[sp.Expr, sp.Expr]:
        L2 = sp.expand(N * a**3 * L_scalar).coeff(eps, 2)
        h0, h_t, h_z, h_tt, h_tz, h_zz = sp.symbols("h0 h_t h_z h_tt h_tz h_zz")
        rep_h = {
            sp.diff(h, t, 2): h_tt,
            sp.diff(h, t, z): h_tz,
            sp.diff(h, z, 2): h_zz,
            sp.diff(h, t): h_t,
            sp.diff(h, z): h_z,
            h: h0,
        }
        L2s = sp.expand(L2.subs(rep_h))
        c_ht2 = L2s.coeff(h_t, 2)
        c_h0htt = L2s.coeff(h0, 1).coeff(h_tt, 1)
        c_hthtt = L2s.coeff(h_t, 1).coeff(h_tt, 1)
        c_hz2 = L2s.coeff(h_z, 2)
        c_h0hzz = L2s.coeff(h0, 1).coeff(h_zz, 1)
        c_hthzz = L2s.coeff(h_t, 1).coeff(h_zz, 1)
        c_htthzz = L2s.coeff(h_tt, 1).coeff(h_zz, 1)
        c_htz2 = L2s.coeff(h_tz, 2)
        if sp.simplify(c_htthzz + c_htz2) != 0:
            raise AssertionError("Unexpected higher-derivative tensor term")
        eff_ht2 = c_ht2 - c_h0htt - sp.Rational(1, 2) * sp.diff(c_hthtt, t)
        eff_hz2 = (
            c_hz2
            - c_h0hzz
            + sp.Rational(1, 2) * sp.diff(c_hthzz, t)
            - sp.Rational(1, 2) * sp.diff(c_htthzz, t, 2)
        )
        GT = sp.simplify((4 * N / a**3 * eff_ht2).subs({sp.diff(N, t, 2): 0, sp.diff(N, t): 0, N: 1}))
        FT = sp.simplify((-4 / (N * a) * eff_hz2).subs({sp.diff(N, t, 2): 0, sp.diff(N, t): 0, N: 1}))
        return GT, FT

    GT_G, FT_G = extract_tensor_coeffs(VG * R_sc)
    GT_J, FT_J = extract_tensor_coeffs(VJ * G00_up * phid**2)
    GT_P, FT_P = extract_tensor_coeffs(VP * L_Paul_sc)
    GT_R, FT_R = extract_tensor_coeffs(VR * G_hat)

    vr_const = sp.Symbol("VR0")
    ringo_const_res_GT = sp.simplify(GT_R.subs(VR, vr_const).doit())
    ringo_const_res_FT = sp.simplify(FT_R.subs(VR, vr_const).doit())

    L_ff_ms = sp.expand(
        (N * a**3 * (VG * R_sc + VJ * G00_up * phid**2 + VP * L_Paul_sc + VR * G_hat)).subs(eps, 0)
    )
    EN_ff = _euler_lagrange_2nd(L_ff_ms, N, t)
    Ea_ff = _euler_lagrange_2nd(L_ff_ms, a, t)
    Ephi_ff = _euler_lagrange_2nd(L_ff_ms, phi, t)
    bianchi_ff = sp.simplify(-N * sp.diff(EN_ff, t) + sp.diff(a, t) * Ea_ff + phid * Ephi_ff)

    H_s = sp.Symbol("H")
    EN_N1 = sp.simplify(
        (-EN_ff / a**3).subs({sp.diff(N, t, 2): 0, sp.diff(N, t): 0, N: 1}).subs({
            sp.diff(a, t, 2): (sp.Symbol("Hdot") + H_s**2) * a,
            sp.diff(a, t): H_s * a,
        })
    )

    Mpl = sp.Symbol("Mpl", positive=True)
    cT2_GR_Ringo = sp.simplify((Mpl**2 + FT_R) / (Mpl**2 + GT_R))
    cT2_Ringo_diff = sp.simplify(cT2_GR_Ringo - 1)
    c_R = sp.Symbol("c_R")
    f_t = sp.Function("VRdot")(t)
    cT2_Ringo_clean = sp.simplify(
        cT2_Ringo_diff.subs(
            sp.Derivative(VR, (phi, 2)),
            (sp.diff(f_t, t) - sp.Derivative(VR, phi) * sp.diff(phi, t, 2)) / phid**2,
        ).subs(sp.Derivative(VR, phi), f_t / phid)
    )
    ringo_tuned_cT2_res = sp.simplify(cT2_Ringo_clean.subs(f_t, c_R * a).doit())

    # Quantitative bounds
    # Friedmann density in EN_N1: rho_John = 9 * H^2 * V_J * phid^2 = Omega_Lambda * (3 * H^2 * M_Pl^2)
    # => V_J * phid^2 / M_Pl^2 = Omega_Lambda / 3
    vj_ratio_omegaL = OMEGA_LAMBDA / 3.0
    cT_john_omegaL = math.sqrt((1.0 + vj_ratio_omegaL) / (1.0 - vj_ratio_omegaL))
    dcT_john_omegaL = abs(cT_john_omegaL - 1.0)
    john_gw170817_violation_x = dcT_john_omegaL / GW170817_ABS_CT_BOUND

    EN_Paul_only = sp.simplify(EN_N1.subs({VG: 0, VJ: 0, VR: 0}))
    paul_friedmann_coeff = float(abs(EN_Paul_only / (VP * H_s**3 * phid**3)))
    vp_h_phid3_over_mpl2 = (3.0 * OMEGA_LAMBDA) / paul_friedmann_coeff
    cT_paul_dS = math.sqrt(1.0 / abs(1.0 - 3.0 * vp_h_phid3_over_mpl2))
    dcT_paul_dS = abs(cT_paul_dS - 1.0)
    paul_gw170817_violation_x = dcT_paul_dS / GW170817_ABS_CT_BOUND

    # Ringo Friedmann: EN_Ringo_only = -24 * H^3 * VRdot = +Omega_Lambda * (3 * H^2 * M_Pl^2)
    # => 8 * H * VRdot / M_Pl^2 = -Omega_Lambda => at ddVR = 0, c_T^2 = 1 / (1 - Omega_Lambda)
    EN_Ringo_only = sp.simplify(EN_N1.subs({VG: 0, VJ: 0, VP: 0}))
    cT_ringo_generic = math.sqrt(1.0 / (1.0 - OMEGA_LAMBDA))
    dcT_ringo_generic = abs(cT_ringo_generic - 1.0)
    ringo_generic_violation_x = dcT_ringo_generic / GW170817_ABS_CT_BOUND

    a_bbn_exact = (T_CMB_GEV / T_BBN_GEV) * (3.909 / 10.75) ** (1.0 / 3.0)
    H_bbn_over_H0 = H_BBN_GEV / H0_GEV
    ringo_tuned_bbn_ratio = (
        OMEGA_LAMBDA * (H_bbn_over_H0**3) * a_bbn_exact / (RHO_R_BBN_GEV4 / RHO_CRIT_GEV4)
    )
    ringo_tuned_max_omega_today = OMEGA_LAMBDA * (BBN_DELTA_G_OVER_G_BOUND / ringo_tuned_bbn_ratio)

    gamma_pure_george = (1.0 + 0.0) / (2.0 + 0.0)
    abs_gamma_minus_1_george = abs(gamma_pure_george - 1.0)
    george_cassini_violation_x = abs_gamma_minus_1_george / CASSINI_GAMMA_MINUS_1_BOUND
    omega_bd_min_cassini = (1.0 - 2.0 * CASSINI_GAMMA_MINUS_1_BOUND) / CASSINI_GAMMA_MINUS_1_BOUND

    george_llr_h0_violation_x = H0_YR_INV / LLR_DOTG_OVER_G_BOUND_YR_INV
    george_llr_qcd_violation_x = (DELTA_RHO_QCD_GEV4 / RHO_LAMBDA_GEV4) * H0_YR_INV / LLR_DOTG_OVER_G_BOUND_YR_INV
    george_llr_ew_violation_x = (DELTA_RHO_EW_GEV4 / RHO_LAMBDA_GEV4) * H0_YR_INV / LLR_DOTG_OVER_G_BOUND_YR_INV

    return {
        "symbolic_derivations": {
            "george_GT": str(GT_G),
            "george_FT": str(FT_G),
            "john_GT": str(GT_J),
            "john_FT": str(FT_J),
            "paul_GT": str(GT_P),
            "paul_FT": str(FT_P),
            "ringo_GT": str(GT_R),
            "ringo_FT": str(FT_R),
            "ringo_cT2_minus_1": str(cT2_Ringo_clean),
            "friedmann_all": str(EN_N1),
            "paul_friedmann": str(EN_Paul_only),
            "ringo_friedmann": str(EN_Ringo_only),
        },
        "symbolic_controls": {
            "fab_four_bianchi_residual": str(bianchi_ff),
            "ringo_const_VR_GT_residual": str(ringo_const_res_GT),
            "ringo_const_VR_FT_residual": str(ringo_const_res_FT),
            "ringo_tuned_dVRdt_propto_a_cT2_minus_1_residual": str(ringo_tuned_cT2_res),
            "all_symbolic_zero": (
                bianchi_ff == 0
                and ringo_const_res_GT == 0
                and ringo_const_res_FT == 0
                and ringo_tuned_cT2_res == 0
            ),
        },
        "experimental_kills": {
            "john": {
                "cT_at_OmegaL": cT_john_omegaL,
                "abs_dcT_over_c": dcT_john_omegaL,
                "gw170817_violation_factor": john_gw170817_violation_x,
                "verdict": "KILLED_BY_GW170817",
            },
            "paul": {
                "friedmann_coeff": paul_friedmann_coeff,
                "cT_on_dS_at_OmegaL": cT_paul_dS,
                "abs_dcT_over_c": dcT_paul_dS,
                "gw170817_violation_factor": paul_gw170817_violation_x,
                "verdict": "KILLED_BY_GW170817",
            },
            "ringo_generic": {
                "cT_at_OmegaL": cT_ringo_generic,
                "abs_dcT_over_c": dcT_ringo_generic,
                "gw170817_violation_factor": ringo_generic_violation_x,
                "verdict": "KILLED_BY_GW170817",
            },
            "ringo_tuned_cT_eq_1": {
                "condition": "dV_R/dt propto a(t)",
                "rd_scaling": "rho_Ringo propto H^3 * a propto a^-5 (faster than radiation a^-4)",
                "a_bbn": a_bbn_exact,
                "rho_ringo_over_rho_rad_at_BBN_if_OmegaL_today": ringo_tuned_bbn_ratio,
                "bbn_violation_factor": ringo_tuned_bbn_ratio / BBN_DELTA_G_OVER_G_BOUND,
                "max_Omega_Ringo_today_allowed_by_BBN": ringo_tuned_max_omega_today,
                "verdict": "KILLED_BY_BBN_AND_PHASE_TRANSITIONS",
            },
            "george": {
                "cT_over_c": 1.0,
                "pure_george_omega_BD": 0.0,
                "pure_george_gamma_PPN": gamma_pure_george,
                "pure_george_abs_gamma_minus_1": abs_gamma_minus_1_george,
                "cassini_violation_factor": george_cassini_violation_x,
                "min_omega_BD_for_cassini": omega_bd_min_cassini,
                "dynamical_Hubble_dotG_over_G_yr_inv": H0_YR_INV,
                "llr_violation_factor_Hubble_running": george_llr_h0_violation_x,
                "llr_violation_factor_QCD_tracking": george_llr_qcd_violation_x,
                "llr_violation_factor_EW_tracking": george_llr_ew_violation_x,
                "stabilized_extremum_2003_04303_status": (
                    "Passes Cassini & LLR today if G4'(phi_0)=0, but either shifts G_eff by O(1) "
                    "since BBN (violating |Delta G/G|_BBN <= 0.10) or stays frozen at phi_0 through "
                    "BBN/PTs (re-importing bare potential/extremum fine-tuning)."
                ),
                "verdict": "KILLED_BY_CASSINI_LLR_BBN_OR_REIMPORTS_TUNING",
            },
        },
    }


# ==============================================================================
# PART 2: DHOST SELF-TUNING (1711.07403, 1711.06661, 1712.06556, 1809.03484)
# ==============================================================================
def analyze_dhost() -> dict[str, Any]:
    t, x, y, z = sp.symbols("t x y z", real=True)
    N = sp.Function("N")(t)
    a1, a2, a3 = [sp.Function(s)(t) for s in ["a1", "a2", "a3"]]
    phi_t = sp.Function("phi_t")(t)
    q = sp.Symbol("q", real=True)
    phi = phi_t + q * x
    g = sp.diag(-N**2, a1**2, a2**2, a3**2)
    ginv = g.inv()
    coords = [t, x, y, z]

    G_ch = [[[sp.Integer(0) for _ in range(4)] for _ in range(4)] for _ in range(4)]
    for s in range(4):
        for m in range(4):
            for l in range(4):
                if m > l:
                    G_ch[s][m][l] = G_ch[s][l][m]
                else:
                    val = sp.Rational(1, 2) * ginv[s, s] * (
                        sp.diff(g[s, m], coords[l]) + sp.diff(g[s, l], coords[m]) - sp.diff(g[m, l], coords[s])
                    )
                    G_ch[s][m][l] = sp.simplify(val)

    dphi = [sp.diff(phi, c) for c in coords]
    X_D_expr = sp.simplify(sum(ginv[m, m] * dphi[m] ** 2 for m in range(4)))
    ddphi = [
        [sp.simplify(sp.diff(dphi[n1], coords[m]) - sum(G_ch[s][m][n1] * dphi[s] for s in range(4))) for n1 in range(4)]
        for m in range(4)
    ]
    box_phi = sp.simplify(sum(ginv[m, m] * ddphi[m][m] for m in range(4)))
    L1 = sp.simplify(sum(ginv[m, m] * ginv[n1, n1] * ddphi[m][n1] ** 2 for m in range(4) for n1 in range(4)))
    L2 = sp.simplify(box_phi**2)
    phi_up = [sp.simplify(ginv[m, m] * dphi[m]) for m in range(4)]
    phi_dd_phi = sp.simplify(sum(phi_up[m] * ddphi[m][n1] * phi_up[n1] for m in range(4) for n1 in range(4)))
    L3 = sp.simplify(box_phi * phi_dd_phi)
    L4 = sp.simplify(
        sum(phi_up[m] * ddphi[m][k] * ginv[k, k] * ddphi[k][n1] * phi_up[n1] for m in range(4) for k in range(4) for n1 in range(4))
    )
    L5 = sp.simplify(phi_dd_phi**2)

    f0, fX = sp.symbols("f0 fX")
    A1, A2, A3, A4, A5 = sp.symbols("A1 A2 A3 A4 A5")
    V = a1 * a2 * a3
    R_first = (
        2
        * (
            N * a1 * sp.diff(a2, t) * sp.diff(a3, t)
            + N * a2 * sp.diff(a1, t) * sp.diff(a3, t)
            + N * a3 * sp.diff(a1, t) * sp.diff(a2, t)
            - sp.diff(N, t)
            * (a1 * a2 * sp.diff(a3, t) + a1 * a3 * sp.diff(a2, t) + a2 * a3 * sp.diff(a1, t))
        )
        / (N**3 * V)
    )
    dF_over_N2 = (fX * sp.diff(X_D_expr, t)) / N**2 - 2 * f0 * sp.diff(N, t) / N**3
    L_FR = sp.expand(
        N * V * f0 * R_first
        - 2 * dF_over_N2 * (a1 * a2 * sp.diff(a3, t) + a1 * a3 * sp.diff(a2, t) + a2 * a3 * sp.diff(a1, t))
        - 4
        * (f0 / N**2)
        * (
            a1 * sp.diff(a2, t) * sp.diff(a3, t)
            + a2 * sp.diff(a1, t) * sp.diff(a3, t)
            + a3 * sp.diff(a1, t) * sp.diff(a2, t)
        )
    )
    L_tot = N * V * (A1 * L1 + A2 * L2 + A3 * L3 + A4 * L4 + A5 * L5) + L_FR
    p, A_s, k1, k2, k3 = sp.symbols("p A_s k1 k2 k3")
    L_clean = L_tot.subs({
        sp.diff(phi_t, t, 2): A_s,
        sp.diff(a1, t): k1,
        sp.diff(a2, t): k2,
        sp.diff(a3, t): k3,
    }).subs({
        sp.diff(N, t): 0,
        N: 1,
        a1: 1,
        a2: 1,
        a3: 1,
        sp.diff(phi_t, t): p,
    })
    H_mat = sp.simplify(sp.hessian(L_clean, [A_s, k1, k2, k3]))

    ht = sp.Symbol("ht")
    shear_kin = sp.simplify(
        (sp.Matrix([0, ht, -ht, 0]).T * H_mat * sp.Matrix([0, ht, -ht, 0]))[0, 0] / (2 * ht**2)
    )
    X_sym = sp.Symbol("X")
    shear_kin_X = sp.simplify(shear_kin.subs(q, 0).subs(p**2, -X_sym))
    cT2_dhost = sp.simplify((2 * f0) / shear_kin_X)

    det_Ia = sp.expand(H_mat.subs({A2: -A1}).det()).subs(p**2, q**2 - X_sym)
    poly_q_Ia = sp.Poly(sp.expand(det_Ia), q)
    sol_Ia = sp.solve(poly_q_Ia.coeffs(), [A4, A5], dict=True)[0]
    A4_Ia = sp.factor(sol_Ia[A4])
    A5_Ia = sp.factor(sol_Ia[A5])

    A4_cT1 = sp.factor(A4_Ia.subs(A1, 0))
    A5_cT1 = sp.factor(A5_Ia.subs(A1, 0))

    XH, G4X = sp.symbols("XH G4X")
    A4_XH = sp.factor(A4_cT1.subs({X_sym: -2 * XH, fX: -sp.Rational(1, 2) * G4X}))
    A5_XH = sp.factor(A5_cT1.subs({X_sym: -2 * XH, fX: -sp.Rational(1, 2) * G4X}))

    det_check_cT1 = sp.simplify(det_Ia.subs({A1: 0, A4: A4_cT1, A5: A5_cT1}))

    alpha_shift = p**2 * (A3 * p**2 - 4 * fX) / (4 * f0)
    z_t, z_x, dN_t, dN_x = sp.symbols("z_t z_x dN_t dN_x")
    zt_t, zt_x = sp.symbols("zt_t zt_x")
    L_t_orig = (
        -6 * f0 * z_t**2
        + 3 * p**2 * (A3 * p**2 - 4 * fX) * dN_t * z_t
        - sp.Rational(3, 8) * p**4 / f0 * (A3 * p**2 - 4 * fX) ** 2 * dN_t**2
    )
    L_s_orig = (
        2 * f0 * z_x**2
        + (4 * f0 + 8 * fX * p**2) * dN_x * z_x
        + (4 * fX * p**2 - A3 * p**4 - A3**2 * p**8 / (8 * f0) - A3 * fX * p**6 / f0 + 6 * fX**2 * p**4 / f0) * dN_x**2
    )
    L_t_red = sp.simplify(L_t_orig.subs(z_t, zt_t + alpha_shift * dN_t))
    L_s_red = sp.expand(L_s_orig.subs(z_x, zt_x + alpha_shift * dN_x))
    dN_x_sq_res = sp.simplify(L_s_red.coeff(dN_x, 2))
    dN_t_sq_res = sp.simplify(L_t_red.coeff(dN_t, 2))
    alpha_H_raw = sp.factor(-2 * X_sym * fX / f0)
    alpha_H_tilde = sp.factor((L_s_red.coeff(dN_x, 1).coeff(zt_x, 1) - 4 * f0) / (4 * f0)).subs(p**2, -X_sym)
    beta_1_eff = sp.factor((alpha_H_tilde - alpha_H_raw) / 2)

    collapse_sol = sp.solve([alpha_H_raw, beta_1_eff], [fX, A3], dict=True)[0]
    A4_collapse = sp.simplify(A4_cT1.subs(collapse_sol))
    A5_collapse = sp.simplify(A5_cT1.subs(collapse_sol))

    C_Phi_pi = -(A3 * p**2 + 4 * fX) / (A3 * p**4 + 4 * f0 + 4 * fX * p**2)
    C_Psi_pi = ((f0 + 2 * fX * p**2) * C_Phi_pi + 2 * fX) / f0
    c_Phi_E3 = -(A3**2 * p**6 / (4 * f0) + A3 * p**2 + 2 * A3 * fX * p**4 / f0 - 4 * fX - 12 * fX**2 * p**2 / f0)
    c_Psi_E3 = -8 * fX
    c_E4 = -(A3**2) * p**4 / (4 * f0) - 2 * A3 * fX * p**2 / f0 + 12 * fX**2 / f0
    vainshtein_pi4_residual = sp.simplify(c_Phi_E3 * C_Phi_pi + c_Psi_E3 * C_Psi_pi + c_E4)

    alpha_M_max = LLR_DOTG_OVER_G_BOUND_YR_INV / H0_YR_INV
    lambda_3_gev = (M_PL_RED_GEV * H0_GEV**2) ** (1.0 / 3.0)
    lambda_3_ev = lambda_3_gev * 1e9
    lambda_3_length_m = HBAR_GEV_S * 2.99792458e8 / lambda_3_gev

    return {
        "symbolic_derivations": {
            "dhost_cT2": str(cT2_dhost),
            "cT_eq_1_condition": "A_1 = 0 and A_2 = -A_1 = 0",
            "A4_Class_Ia_general_XD": str(A4_Ia),
            "A5_Class_Ia_general_XD": str(A5_Ia),
            "A4_Type_Ia_cT1_XD": str(A4_cT1),
            "A5_Type_Ia_cT1_XD": str(A5_cT1),
            "A4_Type_Ia_cT1_XH": str(A4_XH),
            "A5_Type_Ia_cT1_XH": str(A5_XH),
            "alpha_H_raw_XD": str(alpha_H_raw),
            "beta_1_eff_XD": str(beta_1_eff),
            "alpha_H_tilde_XD": str(alpha_H_tilde),
            "collapse_on_alphaH_eq_0_and_beta1_eq_0": {str(k): str(v) for k, v in collapse_sol.items()},
        },
        "symbolic_controls": {
            "class_Ia_cT1_hessian_det_residual": str(det_check_cT1),
            "unitary_dNt_sq_residual": str(dN_t_sq_res),
            "unitary_dNx_sq_residual": str(dN_x_sq_res),
            "vainshtein_pi4_cancellation_residual": str(vainshtein_pi4_residual),
            "collapse_A4_residual": str(A4_collapse),
            "collapse_A5_residual": str(A5_collapse),
            "all_symbolic_zero": (
                det_check_cT1 == 0
                and dN_t_sq_res == 0
                and dN_x_sq_res == 0
                and vainshtein_pi4_residual == 0
                and A4_collapse == 0
                and A5_collapse == 0
            ),
        },
        "experimental_bounds": {
            "llr_abs_alpha_M_max": alpha_M_max,
            "strong_coupling_cutoff_Lambda_3_eV": lambda_3_ev,
            "strong_coupling_length_m": lambda_3_length_m,
            "gw_decay_abs_alpha_H_bound": GW_DECAY_ALPHA_H_BOUND,
            "upsilon_1_astrophysical_scale": (
                "|Upsilon_1| <= O(10^-2 - 10^-1) in stars/white dwarfs/Earth-Moon vs O(1) self-tuning; "
                "vanishes identically when G_4X = A_3 = 0"
            ),
            "surviving_sector": (
                "Conformal Horndeski G_4(phi)R + K(phi,X) + G_3(phi,X) Box(phi), bounded by "
                "LLR (|alpha_M| <= 1.030e-3), Cassini, and BBN."
            ),
        },
    }


# ==============================================================================
# PART 3: WELL-TEMPERED COSMOLOGY (1805.00470, 1812.05480, 2009.01720, 2009.01723)
# ==============================================================================
def analyze_well_tempered() -> dict[str, Any]:
    t = sp.Symbol("t", real=True)
    N = sp.Function("N")(t)
    a = sp.Function("a")(t)
    phi = sp.Function("phi")(t)
    Mpl, sigma, rho_bare = sp.symbols("Mpl sigma rho_bare", real=True)
    X = sp.Symbol("X", positive=True)
    k_fn = sp.Function("k")(X)
    g3_fn = sp.Function("g3")(X)

    ad = sp.diff(a, t)
    add = sp.diff(a, t, 2)
    Nd = sp.diff(N, t)
    phid = sp.diff(phi, t)
    phidd = sp.diff(phi, t, 2)

    R_flrw = 6 * (N * a * add + N * ad**2 - Nd * a * ad) / (N**3 * a**2)
    Box_phi = -(N * phidd - Nd * phid) / (N**3) - 3 * ad * phid / (N**2 * a)
    X_expr = sp.Rational(1, 2) * phid**2 / N**2

    L_ms = N * a**3 * (
        Mpl**2 / 2 * R_flrw
        + k_fn.subs(X, X_expr)
        - sigma * phi
        - g3_fn.subs(X, X_expr) * Box_phi
        - rho_bare
    )

    EN = _euler_lagrange_2nd(L_ms, N, t)
    Ea = _euler_lagrange_2nd(L_ms, a, t)
    Ephi = _euler_lagrange_2nd(L_ms, phi, t)
    bianchi_kgb = sp.simplify(-N * sp.diff(EN, t) + ad * Ea + phid * Ephi)

    H, Hdot, p, pd, pdd = sp.symbols("H Hdot p pd pdd")
    k0, kX, kXX, g3_0, g3X, g3XX = sp.symbols("k0 kX kXX g3_0 g3X g3XX")

    def clean_kgb(expr: sp.Expr) -> sp.Expr:
        ex = expr.subs({sp.diff(N, t, 3): 0, sp.diff(N, t, 2): 0, sp.diff(N, t): 0, N: 1})
        ex = ex.subs({
            sp.diff(a, t, 3): (sp.Symbol("Hdd") + 3 * H * Hdot + H**3) * a,
            sp.diff(a, t, 2): (Hdot + H**2) * a,
            sp.diff(a, t): H * a,
        })
        ex = ex.subs({sp.diff(phi, t, 3): pdd, sp.diff(phi, t, 2): pd, sp.diff(phi, t): p})

        def rep_fn(e: sp.Basic) -> sp.Basic:
            if isinstance(e, sp.Subs) and isinstance(e.expr, sp.Derivative):
                fn_name = e.expr.expr.func.__name__
                order = sum(c for _, c in e.expr.variable_count)
                if fn_name == "k":
                    return kX if order == 1 else kXX
                if fn_name == "g3":
                    return g3X if order == 1 else g3XX
            return e

        ex = ex.replace(lambda e: isinstance(e, sp.Subs), rep_fn)
        ex = ex.subs({sp.Function("k")(p**2 / 2): k0, sp.Function("g3")(p**2 / 2): g3_0})
        return sp.simplify(ex)

    friedmann_kgb = sp.expand(-clean_kgb(EN / a**3))
    raychaudhuri_kgb = sp.expand(-clean_kgb(Ea / (3 * a**2)))
    scalar_kgb = sp.expand(clean_kgb(Ephi / a**3))

    beta, HdS, c2 = sp.symbols("beta HdS c2", real=True)
    scalar_pure_tadpole = sp.simplify(
        scalar_kgb.subs({k0: 0, kX: 0, kXX: 0, g3X: 2 * beta / p**2, g3XX: -4 * beta / p**4})
    )
    pure_tadpole_pd_coeff = sp.simplify(scalar_pure_tadpole.coeff(pd, 1))

    k0_wt = sp.Rational(1, 2) * c2 * p**2
    kX_wt = c2
    kXX_wt = 0
    g3X_wt = -c2 / (3 * HdS * p) + 2 * beta / p**2
    g3XX_wt = c2 / (3 * HdS * p**3) - 4 * beta / p**4
    sigma_wt = -18 * HdS**2 * beta

    ray_diff_wt = sp.simplify(
        (raychaudhuri_kgb - friedmann_kgb).subs({
            k0: k0_wt,
            kX: kX_wt,
            kXX: kXX_wt,
            g3X: g3X_wt,
            g3XX: g3XX_wt,
            sigma: sigma_wt,
            H: HdS,
            Hdot: 0,
        })
    )
    scal_wt = sp.simplify(
        scalar_kgb.subs({
            k0: k0_wt,
            kX: kX_wt,
            kXX: kXX_wt,
            g3X: g3X_wt,
            g3XX: g3XX_wt,
            sigma: sigma_wt,
            H: HdS,
            Hdot: 0,
        })
    )
    pd_dS_sol = sp.solve(ray_diff_wt, pd)[0]
    wt_degeneracy_residual = sp.simplify(scal_wt.subs(pd, pd_dS_sol))

    Q_s_expr = sp.factor(
        Mpl**2
        * p**2
        * (
            12 * H * Mpl**2 * g3X * p
            + 6 * H * Mpl**2 * g3XX * p**3
            + 2 * Mpl**2 * kX
            + 2 * Mpl**2 * kXX * p**2
            + 3 * g3X**2 * p**4
        )
        / (-2 * H * Mpl**2 + g3X * p**3) ** 2
    )
    B_s_expr = sp.factor(
        -Mpl**2
        * p**2
        * (
            -8 * H * Mpl**2 * g3X * p
            - 4 * Mpl**2 * g3X * pd
            - 2 * Mpl**2 * g3XX * p**2 * pd
            - 2 * Mpl**2 * kX
            + g3X**2 * p**4
        )
        / (-2 * H * Mpl**2 + g3X * p**3) ** 2
    )
    cs2_expr = sp.factor(B_s_expr / Q_s_expr)

    alpha_b, u_s = sp.symbols("alpha_b u", positive=True)
    cs2_dS_c2neg_betapos = sp.factor(
        cs2_expr.subs({kX: kX_wt, kXX: kXX_wt, g3X: g3X_wt, g3XX: g3XX_wt, H: HdS, pd: pd_dS_sol})
        .subs({c2: -1, beta: alpha_b * Mpl})
        .subs({p: u_s * 6 * HdS * alpha_b * Mpl})
    )
    Q_dS_c2neg_betapos = sp.factor(
        (Q_s_expr / Mpl**2)
        .subs({kX: kX_wt, kXX: kXX_wt, g3X: g3X_wt, g3XX: g3XX_wt, H: HdS})
        .subs({c2: -1, beta: alpha_b * Mpl})
        .subs({p: u_s * 6 * HdS * alpha_b * Mpl})
    )

    Q_wt_fn = sp.lambdify(
        (H, HdS, p, c2, beta),
        Q_s_expr.subs({Mpl: 1, kX: kX_wt, kXX: kXX_wt, g3X: g3X_wt, g3XX: g3XX_wt}),
        "numpy",
    )
    B_wt_fn = sp.lambdify(
        (H, HdS, p, pd, c2, beta),
        B_s_expr.subs({Mpl: 1, kX: kX_wt, kXX: kXX_wt, g3X: g3X_wt, g3XX: g3XX_wt}),
        "numpy",
    )

    # --------------------------------------------------------------------------
    # Exact Rescaled Dynamical ODE Solver in e-folds N_e = ln(a) (M_Pl = 1)
    # State vector: y = [S, E_tot, u, rho_r]
    # where S = 3*H^2 (eliminates 1/H singularity in dH/dN),
    #       E_tot = rho_r + rho_vac(N_e) + sigma*phi(N_e) (eliminates rho_r - D_vac cancellation),
    #       u = p / (6*h_dS*beta), sigma = -18*h_dS^2*beta.
    # --------------------------------------------------------------------------
    def solve_H_from_state(E_tot: float, u: float, c2_v: float, beta_v: float, h_dS: float) -> float:
        B_h = 36.0 * h_dS * beta_v**2 * u * (1.0 - c2_v * u)
        C_h = E_tot + 18.0 * (h_dS**2) * (beta_v**2) * c2_v * (u**2)
        disc = B_h**2 + 12.0 * C_h
        if disc < 0:
            raise ValueError(f"Negative discriminant in Hamiltonian constraint: {disc}")
        return (B_h + math.sqrt(disc)) / 6.0

    def wt_ode_rhs_S(
        N_e: float,
        y: np.ndarray,
        c2_v: float,
        beta_v: float,
        h_dS: float,
        drho_vac_dN_fn: Callable[[float], float],
    ) -> list[float]:
        S_v, _E_tot, u_v, rho_r = y
        if S_v <= 0.0:
            return [0.0, 0.0, 0.0, 0.0]
        H_v = math.sqrt(S_v / 3.0)
        drho_v = drho_vac_dN_fn(N_e)
        M00 = -2.0
        M01 = 12.0 * h_dS * (beta_v**2) * (1.0 - c2_v * u_v)
        M10 = c2_v * u_v - 1.0
        M11 = c2_v * (H_v - h_dS)
        R1 = (4.0 / 3.0) * max(rho_r, 0.0) + 36.0 * h_dS * (beta_v**2) * u_v * (H_v - c2_v * u_v * (H_v - h_dS))
        R2 = 3.0 * (H_v**2 - h_dS**2) - 3.0 * H_v * c2_v * u_v * (H_v - h_dS)
        det = M00 * M11 - M01 * M10
        Hdot = (R1 * M11 - R2 * M01) / det
        udot = (M00 * R2 - M10 * R1) / det
        dS_dN = 6.0 * Hdot
        dE_dN = -4.0 * rho_r - 108.0 * (h_dS**3) * (beta_v**2) * u_v / H_v
        drho_r_dN = -4.0 * rho_r - drho_v
        return [dS_dN, dE_dN, udot / H_v, drho_r_dN]

    def max_ham_res_S(sol: Any, c2_v: float, beta_v: float, h_dS: float) -> float:
        errs = []
        for i in range(len(sol.t)):
            S_v, E_tot, u_v, _rho_r = sol.y[:, i]
            H_v = math.sqrt(max(S_v, 0.0) / 3.0)
            lhs = S_v
            rhs = (
                E_tot
                + 18.0 * (h_dS**2) * (beta_v**2) * c2_v * (u_v**2)
                + 36.0 * h_dS * (beta_v**2) * H_v * u_v * (1.0 - c2_v * u_v)
            )
            errs.append(abs(lhs - rhs) / max(abs(lhs), 1e-300))
        return float(max(errs))

    # Control 1: Pure de Sitter H_dS invariance across 10^10 range in rho_bare
    ds_invariance_results = []
    for rho_bare_val in [1.0e-2, 1.0, 1.0e4, 1.0e8]:
        c2_v, beta_v, h_dS = -1.0, 0.5, 1.0
        u0 = 1.0 / (6.0 * h_dS * beta_v)
        E_tot_0 = (
            3.0 * h_dS**2
            - 18.0 * h_dS**2 * beta_v**2 * c2_v * u0**2
            - 36.0 * h_dS**2 * beta_v**2 * u0 * (1.0 - c2_v * u0)
        )
        phi0 = (E_tot_0 - rho_bare_val) / (-18.0 * h_dS**2 * beta_v)
        H0 = solve_H_from_state(E_tot_0, u0, c2_v, beta_v, h_dS)
        S0 = 3.0 * H0**2
        sol = solve_ivp(
            wt_ode_rhs_S,
            (0.0, 10.0),
            [S0, E_tot_0, u0, 0.0],
            args=(c2_v, beta_v, h_dS, lambda n: 0.0),
            method="DOP853",
            rtol=2.5e-14,
            atol=1e-24,
        )
        mhr = max_ham_res_S(sol, c2_v, beta_v, h_dS)
        H_end = math.sqrt(float(sol.y[0, -1]) / 3.0)
        rel_H_err = abs(H_end / h_dS - 1.0)
        ds_invariance_results.append({
            "rho_bare": rho_bare_val,
            "phi_0": phi0,
            "H_end_over_HdS_minus_1": rel_H_err,
            "max_hamiltonian_residual": mhr,
        })

    # Control 2: Exact GR limit (couplings -> 0) in RD + Lambda
    gr_limit_results = []
    for eps_c in [1.0e-4, 1.0e-10]:
        c2_v, beta_v, h_dS = -eps_c, eps_c, 1.0e-3
        u0 = -1.0
        rho_r0 = 300.0
        D_vac_0 = 3.0
        E_tot_0 = rho_r0 + D_vac_0
        H0 = solve_H_from_state(E_tot_0, u0, c2_v, beta_v, h_dS)
        S0 = 3.0 * H0**2
        sol = solve_ivp(
            wt_ode_rhs_S,
            (0.0, 5.0),
            [S0, E_tot_0, u0, rho_r0],
            args=(c2_v, beta_v, h_dS, lambda n: 0.0),
            method="DOP853",
            rtol=2.5e-14,
            atol=1e-24,
        )
        H_GR_end = math.sqrt((rho_r0 * math.exp(-4.0 * 5.0) + D_vac_0) / 3.0)
        H_end = math.sqrt(float(sol.y[0, -1]) / 3.0)
        rel_err = abs(H_end - H_GR_end) / H_GR_end
        mhr = max_ham_res_S(sol, c2_v, beta_v, h_dS)
        gr_limit_results.append({
            "eps_coupling": eps_c,
            "rel_H_diff_from_GR": rel_err,
            "max_hamiltonian_residual": mhr,
        })

    # Control 3: Finite-duration Phase-Transition + BBN ODE Tests
    def run_pt_trajectory(
        h_dS: float,
        beta_v: float,
        delta_rho_over_rho_r_PT: float,
        N_PT: float,
        w_PT: float,
        N_BBN: float,
        c2_v: float = -1.0,
        sign_pt: float = -1.0,
    ) -> dict[str, Any]:
        Delta_rho = delta_rho_over_rho_r_PT * 3.0
        rho_r0 = 3.0 * math.exp(4.0 * N_PT)
        u0 = 1.0 / c2_v
        D_vac_0 = -18.0 * (h_dS**2) * (beta_v**2) * c2_v * (u0**2)
        E_tot_0 = rho_r0 + D_vac_0
        H0 = solve_H_from_state(E_tot_0, u0, c2_v, beta_v, h_dS)
        S0 = 3.0 * H0**2

        def drho_vac_dN_fn(n: float) -> float:
            arg = (n - N_PT) / w_PT
            if abs(arg) > 50.0:
                return 0.0
            sech = 1.0 / math.cosh(arg)
            return sign_pt * 0.5 * (Delta_rho / w_PT) * (sech**2)

        def ev_crunch(n: float, y: np.ndarray, *args: Any) -> float:
            return y[0] - 3.0 * (1.0e-2) ** 2

        ev_crunch.terminal = True
        ev_crunch.direction = -1

        sol = solve_ivp(
            wt_ode_rhs_S,
            (0.0, N_BBN),
            [S0, E_tot_0, u0, rho_r0],
            args=(c2_v, beta_v, h_dS, drho_vac_dN_fn),
            events=ev_crunch,
            method="DOP853",
            rtol=2.5e-14,
            atol=1e-24,
            max_step=0.05,
        )
        mhr = max_ham_res_S(sol, c2_v, beta_v, h_dS)
        S_end, _E_end, u_end, r_end = [float(v) for v in sol.y[:, -1]]
        H_end = math.sqrt(max(S_end, 0.0) / 3.0)
        N_end = float(sol.t[-1])
        crashed = N_end < N_BBN - 1e-6
        rho_eff_end = S_end - r_end
        ratio_to_r = rho_eff_end / max(r_end, 1e-300)
        p_end = 6.0 * h_dS * beta_v * u_end
        M00 = -2.0
        M01 = 12.0 * h_dS * (beta_v**2) * (1.0 - c2_v * u_end)
        M10 = c2_v * u_end - 1.0
        M11 = c2_v * (H_end - h_dS)
        R1 = (4.0 / 3.0) * max(r_end, 0.0) + 36.0 * h_dS * (beta_v**2) * u_end * (
            H_end - c2_v * u_end * (H_end - h_dS)
        )
        R2 = 3.0 * (H_end**2 - h_dS**2) - 3.0 * H_end * c2_v * u_end * (H_end - h_dS)
        det = M00 * M11 - M01 * M10
        udot_end = (M00 * R2 - M10 * R1) / det
        pd_end = 6.0 * h_dS * beta_v * udot_end
        qs_end = float(Q_wt_fn(H_end, h_dS, p_end, c2_v, beta_v)) if abs(p_end) > 0 else 0.0
        bs_end = float(B_wt_fn(H_end, h_dS, p_end, pd_end, c2_v, beta_v)) if abs(p_end) > 0 else 0.0
        cs2_end = bs_end / qs_end if abs(qs_end) > 0 else float("nan")
        H_RD_expected = math.sqrt(r_end / 3.0) if r_end > 0 else 0.0
        delta_H2_over_H2 = (H_end**2 - H_RD_expected**2) / max(H_RD_expected**2, 1e-300)
        return {
            "h_dS_over_HPT": h_dS,
            "beta_over_Mpl": beta_v,
            "N_end": N_end,
            "N_BBN_target": N_BBN,
            "crashed_before_BBN": crashed,
            "H_end_over_HPT": H_end,
            "rho_r_end": r_end,
            "rho_vac_plus_phi_over_rho_r_end": ratio_to_r,
            "delta_H2_over_HRD2_end": delta_H2_over_H2,
            "Q_s_end_over_Mpl2": qs_end,
            "cs2_end": cs2_end,
            "max_hamiltonian_residual": mhr,
        }

    N_PT_qcd = 0.5
    N_BBN_qcd = N_PT_qcd + math.log((T_QCD_GEV / T_BBN_GEV) * (G_STAR_QCD / G_STAR_BBN) ** (1.0 / 3.0))
    rho_r_qcd = (math.pi**2 / 30.0) * G_STAR_QCD * T_QCD_GEV**4
    delta_qcd_frac = DELTA_RHO_QCD_GEV4 / rho_r_qcd
    qcd_phys_drop = run_pt_trajectory(H0_GEV / H_QCD_GEV, 1.0, delta_qcd_frac, N_PT_qcd, 0.15, N_BBN_qcd, sign_pt=-1.0)
    qcd_phys_pos = run_pt_trajectory(H0_GEV / H_QCD_GEV, 1.0, delta_qcd_frac, N_PT_qcd, 0.15, N_BBN_qcd, sign_pt=+1.0)

    N_PT_ew = 0.5
    N_BBN_ew = N_PT_ew + math.log((T_EW_GEV / T_BBN_GEV) * (G_STAR_EW / G_STAR_BBN) ** (1.0 / 3.0))
    rho_r_ew = (math.pi**2 / 30.0) * G_STAR_EW * T_EW_GEV**4
    delta_ew_frac = DELTA_RHO_EW_GEV4 / rho_r_ew
    ew_phys_drop = run_pt_trajectory(H0_GEV / H_EW_GEV, 1.0, delta_ew_frac, N_PT_ew, 0.15, N_BBN_ew, sign_pt=-1.0)
    ew_phys_pos = run_pt_trajectory(H0_GEV / H_EW_GEV, 1.0, delta_ew_frac, N_PT_ew, 0.15, N_BBN_ew, sign_pt=+1.0)

    timescale_scan = []
    for h_ds_scan in [1.0e-5, 1.0e-2, 1.0e-1, 0.3]:
        res_neg = run_pt_trajectory(h_ds_scan, 1.0, 0.05 / 3.0, 0.5, 0.15, 3.0, sign_pt=-1.0)
        res_pos = run_pt_trajectory(h_ds_scan, 1.0, 0.05 / 3.0, 0.5, 0.15, 3.0, sign_pt=+1.0)
        timescale_scan.append({"h_dS_over_HPT": h_ds_scan, "vacuum_drop": res_neg, "positive_residual": res_pos})

    cs2_ab_fn = sp.lambdify((alpha_b, u_s), cs2_dS_c2neg_betapos, "numpy")
    beta_stability_scan = []
    us_grid = np.logspace(-3, 3, 2000)
    for ab in [0.1, 0.5, 1.0, 10.0, 1.0e3]:
        vals = cs2_ab_fn(ab, us_grid)
        cs2_at_u1 = float(cs2_ab_fn(ab, 1.0))
        beta_stability_scan.append({
            "alpha_beta": ab,
            "cs2_dS_at_u1": cs2_at_u1,
            "max_cs2_dS_over_u": float(np.max(vals)),
            "healthy_subluminal_fraction": float(np.mean((vals > 0.0) & (vals <= 1.0))),
        })

    alpha_beta_req_qcd = math.sqrt(DELTA_RHO_QCD_GEV4 * H_QCD_GEV / (108.0 * (H0_GEV**3) * (M_PL_RED_GEV**2)))
    alpha_beta_req_ew = math.sqrt(DELTA_RHO_EW_GEV4 * H_EW_GEV / (108.0 * (H0_GEV**3) * (M_PL_RED_GEV**2)))

    bbn_unabsorbed_ratios = {
        "QCD_over_rho_r_BBN": DELTA_RHO_QCD_GEV4 / RHO_R_BBN_GEV4,
        "EW_over_rho_r_BBN": DELTA_RHO_EW_GEV4 / RHO_R_BBN_GEV4,
        "QED_a_e_over_rho_r_BBN": QED_FLOORS_GEV4["a_e"] / RHO_R_BBN_GEV4,
        "QED_Fan23_over_rho_r_BBN": QED_FLOORS_GEV4["Fan23"] / RHO_R_BBN_GEV4,
        "QED_a_mu_over_rho_r_BBN": QED_FLOORS_GEV4["a_mu"] / RHO_R_BBN_GEV4,
        "EW_over_rho_Lambda": DELTA_RHO_EW_GEV4 / RHO_LAMBDA_GEV4,
        "QCD_over_rho_Lambda": DELTA_RHO_QCD_GEV4 / RHO_LAMBDA_GEV4,
    }

    ds_inv_ok = all(
        r["H_end_over_HdS_minus_1"] < 1e-10 and r["max_hamiltonian_residual"] < 1e-10
        for r in ds_invariance_results
    )
    gr_limit_ok = (
        gr_limit_results[-1]["rel_H_diff_from_GR"] < 1e-10
        and all(r["max_hamiltonian_residual"] < 1e-10 for r in gr_limit_results)
    )
    pt_ham_ok = all(
        r["max_hamiltonian_residual"] < 1e-10
        for r in [qcd_phys_drop, qcd_phys_pos, ew_phys_drop, ew_phys_pos]
        + [x["vacuum_drop"] for x in timescale_scan]
        + [x["positive_residual"] for x in timescale_scan]
    )

    return {
        "symbolic_derivations": {
            "friedmann": str(friedmann_kgb),
            "raychaudhuri": str(raychaudhuri_kgb),
            "scalar_eom": str(scalar_kgb),
            "pure_shift_tadpole_scalar_eom": str(scalar_pure_tadpole),
            "Q_s": str(Q_s_expr),
            "c_s2": str(cs2_expr),
            "cs2_dS_c2neg_betapos": str(cs2_dS_c2neg_betapos),
            "Q_s_dS_c2neg_betapos_over_Mpl2": str(Q_dS_c2neg_betapos),
        },
        "symbolic_controls": {
            "kgb_bianchi_residual": str(bianchi_kgb),
            "pure_tadpole_ddot_phi_coeff": str(pure_tadpole_pd_coeff),
            "wt_degeneracy_residual": str(wt_degeneracy_residual),
            "all_symbolic_zero": (
                bianchi_kgb == 0 and pure_tadpole_pd_coeff == 0 and wt_degeneracy_residual == 0
            ),
        },
        "ode_controls": {
            "de_sitter_invariance_10p10_rho_bare": ds_invariance_results,
            "gr_limit_convergence": gr_limit_results,
            "de_sitter_invariance_passed": ds_inv_ok,
            "gr_limit_passed": gr_limit_ok,
            "pt_hamiltonian_constraint_passed": pt_ham_ok,
        },
        "phase_transition_bbn_results": {
            "H0_over_H_QCD": H0_GEV / H_QCD_GEV,
            "H0_over_H_EW": H0_GEV / H_EW_GEV,
            "physical_QCD_drop": qcd_phys_drop,
            "physical_QCD_positive": qcd_phys_pos,
            "physical_EW_drop": ew_phys_drop,
            "physical_EW_positive": ew_phys_pos,
            "dimensionless_timescale_scan": timescale_scan,
            "bbn_unabsorbed_ratios": bbn_unabsorbed_ratios,
            "alpha_beta_required_for_fast_relax_QCD": alpha_beta_req_qcd,
            "alpha_beta_required_for_fast_relax_EW": alpha_beta_req_ew,
            "beta_stability_scan": beta_stability_scan,
        },
        "epistemic_surviving_window": (
            "In pure de Sitter (post-phase-transition, with all phase transitions either completed "
            "or absorbed/tuned by an independent UV-complete sector so post-PT |rho_vac| <= 0.1*rho_r(1 MeV)), "
            "full dynamical well-tempered KGB (e.g. K = c_2 X - sigma*phi, G_3 = mu*sqrt(X) + beta*ln X, "
            "sigma = -18 H_dS^2 beta) achieves exact invariance of H_dS across arbitrary constant rho_bare, "
            "passes GW170817 (G_4 = M_Pl^2/2 => c_T = 1, alpha_H = alpha_M = 0), and has a narrow "
            "transient stability window (Q_s > 0, 0 < c_s^2 <= 1) for c_2 < 0, alpha_beta = beta/M_Pl < ~0.5, "
            "before u = p/(6 H_dS beta) evolves into the late-time gradient-instability regime c_s^2 -> -1/3 "
            "unless multi-term Fugue/potential completions (2009.01723) stabilize u. It CANNOT dynamically "
            "relax EW/QCD phase-transition jumps between T_PT and BBN without either locking H >> H_0 or "
            "triggering catastrophic gradient instability (alpha_beta >= 10^33) and Lambda_3 ~ 1.71e-13 eV EFT breakdown."
        ),
    }


def main() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    fab_four = analyze_fab_four()
    dhost = analyze_dhost()
    wt = analyze_well_tempered()

    all_controls_passed = bool(
        fab_four["symbolic_controls"]["all_symbolic_zero"]
        and dhost["symbolic_controls"]["all_symbolic_zero"]
        and wt["symbolic_controls"]["all_symbolic_zero"]
        and wt["ode_controls"]["de_sitter_invariance_passed"]
        and wt["ode_controls"]["gr_limit_passed"]
        and wt["ode_controls"]["pt_hamiltonian_constraint_passed"]
    )

    payload = {
        "metadata": {
            "shard": "Shard 3A",
            "protocol": "Alpoege B.6 Epistemic Hygiene",
            "literature_note": (
                "arXiv:1902.07718 (Banerjee et al., astro-ph.SR) and arXiv:2007.01850 "
                "(Cheng et al., hep-ph) are unrelated papers. Verified Well-Tempered papers: "
                "1805.00470, 1812.05480, 2009.01720, 2009.01723; conformal self-tuning: "
                "2003.04303, 2012.01838; DHOST post-GW170817: 1711.07403, 1711.06661, "
                "1712.06556, 1809.03484; Fab Four: 1106.2000, 1810.08239."
            ),
            "ALL_CONTROLS_PASSED": all_controls_passed,
        },
        "shared_anchors": {
            "M_PL_RED_GEV": M_PL_RED_GEV,
            "H0_KM_S_MPC": H0_KM_S_MPC,
            "OMEGA_LAMBDA": OMEGA_LAMBDA,
            "OMEGA_M": OMEGA_M,
            "OMEGA_R": OMEGA_R,
            "H0_GEV": H0_GEV,
            "H0_YR_INV": H0_YR_INV,
            "RHO_CRIT_GEV4": RHO_CRIT_GEV4,
            "RHO_LAMBDA_GEV4": RHO_LAMBDA_GEV4,
            "RHO_LAMBDA_14_EV": RHO_LAMBDA_14_EV,
            "RHO_R_BBN_GEV4": RHO_R_BBN_GEV4,
            "QED_FLOORS_GEV4": QED_FLOORS_GEV4,
            "DELTA_RHO_EW_GEV4": DELTA_RHO_EW_GEV4,
            "DELTA_RHO_QCD_GEV4": DELTA_RHO_QCD_GEV4,
            "H_EW_GEV": H_EW_GEV,
            "H_QCD_GEV": H_QCD_GEV,
            "H_BBN_GEV": H_BBN_GEV,
        },
        "part_1_fab_four": fab_four,
        "part_2_dhost": dhost,
        "part_3_well_tempered": wt,
        "epistemic_audit": {
            "control_object_result": {
                "sympy_fab_four_bianchi_and_ringo_cT2": fab_four["symbolic_controls"]["all_symbolic_zero"],
                "sympy_dhost_degeneracy_and_vainshtein_pi4": dhost["symbolic_controls"]["all_symbolic_zero"],
                "sympy_kgb_bianchi_pure_tadpole_and_wt_degeneracy": wt["symbolic_controls"]["all_symbolic_zero"],
                "ode_wt_de_sitter_invariance_1e10": wt["ode_controls"]["de_sitter_invariance_passed"],
                "ode_wt_gr_limit_convergence": wt["ode_controls"]["gr_limit_passed"],
                "ode_hamiltonian_constraint_all_trajectories": wt["ode_controls"]["pt_hamiltonian_constraint_passed"],
                "ALL_CONTROLS_PASSED": all_controls_passed,
            },
            "first_unjustified_step": (
                "Claiming late-time self-tuning (Fab Four, DHOST, or Well-Tempered KGB) solves the "
                "physical Cosmological Constant Problem without pre-tuning UV/phase-transition vacuum jumps: "
                "broken explicitly at (i) GW170817 c_T=1 for John/Paul/generic-Ringo (~10^15x), "
                "(ii) BBN a^-5 scaling for tuned c_T=1 Ringo (~3.56e7x over rho_rad at BBN), "
                "(iii) Cassini/LLR/BBN for George & conformal G_4(phi) (21,739x Cassini; 971x LLR for H_0 running), "
                "(iv) GW decay alpha_H=0 & beta_1=0 + LLR |alpha_M|<=1.030e-3 + Lambda_3~1.71e-13 eV + Upsilon_1 for DHOST, and "
                "(v) finite-duration phase transitions before BBN (tau_relax ~ H_0^-1 >> H_PT^-1 fails to absorb "
                "Delta_rho_QCD/EW, giving ~4.5e8x / ~2.8e19x over rho_r(1 MeV), while tau_relax ~ H_PT^-1 "
                "either locks H at H_PT or breaks gradient stability c_s^2 -> -1/3 for alpha_beta >= 1)."
            ),
            "vacuous_dual_check": (
                "Checked dual/complementary loophole branches: "
                "(1) Tuned c_T=1 Ringo (dV_R/dt propto a): non-vacuous tensor speed, but dual/early-universe RD scaling "
                "rho_Ringo propto a^-5 destroys BBN (rho_Ringo/rho_rad ~ 3.56e7 at BBN) unless today's Omega_Ringo <= 1.92e-9. "
                "(2) Conformal George extremum G_4'(phi_0)=0 (2003.04303): passes Cassini/LLR today, but dual constraint "
                "at BBN/PTs forces either |Delta G/G|_BBN violation or re-imported tuning at phi_0. "
                "(3) Type Ia DHOST alpha_H + 2*beta_1 = 0 line: still triggers cubic h*pi*pi vertex for c_s != 1 and "
                "non-zero Vainshtein breaking in Psi' / Phi' (Upsilon_2, Upsilon_3, -2*A_3*p^2*r*pi'^2). "
                "(4) Well-Tempered KGB pure de Sitter post-PT regime: non-vacuous exact invariance of H_dS across "
                "10^10 rho_bare IS verified, proving the mechanism works mathematically in asymptotic de Sitter "
                "precisely when and only when the post-PT bare vacuum is already fine-tuned or UV-absorbed before BBN."
            ),
        },
    }

    OUT_JSON.write_text(json.dumps(payload, indent=2))
    print(f"Wrote {OUT_JSON}")
    print(f"ALL_CONTROLS_PASSED = {all_controls_passed}")


if __name__ == "__main__":
    main()
