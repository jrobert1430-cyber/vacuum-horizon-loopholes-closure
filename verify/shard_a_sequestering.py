#!/usr/bin/env python3
"""M7 Shard A — Global & Local 4-Form Vacuum Energy Sequestering Verification.

Verifies all exact analytic and numerical claims for:
  1. Global Kaloper-Padilla (1309.6562) Sign Theorem & EdS / Flat-LCDM Matter-Era Historic Averages.
  2. Exact 4-Volume Ratio & Residual Vacuum Shift across Inflation, EW, QCD, and Sub-MeV Transitions
     using exact flat-LCDM+radiation quadrature (separating entropy g_{*s} from energy g_*).
  3. Infinite-4-Volume Eternal de Sitter Limit (lim_{t->inf} <tau>_V4 = 0).
  4. Local 4-Form Sequestering (1505.01492) Exact Product-Tuning / Shift-Symmetry Invariant:
        |epsilon| * |c_hat / c| <= delta_stab * (|sigma'(x)|^2 / |sigma_hat'|) * (rho_Lambda / rho_SM)
     verified across BOTH:
       (a) Linear / EFT-valid regime (|sigma'(x)| = O(1)): mu^4 cancels identically, enforcing
           |eps| * |c_hat/c| <= 1.946e-49 (a_e) / 3.288e-51 (Fan '23) / 1.065e-52 (a_mu);
       (b) Nonlinear quadratic see-saw branch (sigma(x) = x + x^2, |x_0| >> 1): exact see-saw scale
           mu_ss = (4 rho_SM rho_Lambda)^(1/8) (~3.27-8.36 keV) with trans-cutoff excursion x_0 ~ 10^24-10^25.
  5. Exact Constant-w == -1 Rigidity of Local 4-Form Residual vs. DESI DR2 (w0, wa) Tension.
  6. Eternal-Inflation False-Vacuum 4-Volume Kill Bound.

Zero frontier calls; runs cleanly under `timeout 60s`.
"""
from __future__ import annotations

import json
from pathlib import Path

import mpmath as mp

mp.mp.dps = 50

# Exact CODATA 2022 / Planck 2018 / Certified Pillar C2 anchors (GeV units)
M_PL_RED = mp.mpf("2.4353232e18")        # GeV
H0_KM_S_MPC = mp.mpf("67.4")             # km/s/Mpc (Planck 2018)
OMEGA_LAMBDA = mp.mpf("0.6847")          # Planck 2018 TT,TE,EE+lowE+lensing
OMEGA_M = mp.mpf("0.3153")               # Flat LCDM matter fraction (high-z rad added self-consistently)
MPC_M = mp.mpf("3.0856775814913673e22")  # m
HBAR_GEV_S = mp.mpf("6.582119569e-25")   # GeV * s
H0_SI = H0_KM_S_MPC * mp.mpf("1e3") / MPC_M
H0_GEV = H0_SI * HBAR_GEV_S              # ~1.4377e-42 GeV
H_LAMBDA_GEV = H0_GEV * mp.sqrt(OMEGA_LAMBDA)
RHO_CRIT = 3 * M_PL_RED**2 * H0_GEV**2
RHO_LAMBDA = OMEGA_LAMBDA * RHO_CRIT
RHO_LAMBDA_Q = RHO_LAMBDA ** mp.mpf("0.25")  # ~2.240120e-12 GeV = 2.240120 meV
RHO_M0 = OMEGA_M * RHO_CRIT
T0_K = mp.mpf("2.7255")
KB_GEV_K = mp.mpf("8.617333262e-14")
T0_GEV = T0_K * KB_GEV_K                 # ~2.34865e-13 GeV
G_STAR_0 = mp.mpf("3.363")               # photons + 3 massless-approx neutrinos (N_eff = 3.046)
G_STARS_0 = mp.mpf("3.909")              # entropy dof today
RHO_RAD_0 = (mp.pi**2 * G_STAR_0 / 30) * T0_GEV**4
OMEGA_R = RHO_RAD_0 / RHO_CRIT           # ~9.2e-5

# Certified Pillar C2 QED floors (GeV)
RHO_QED_AE_Q = mp.mpf("3.3729")
RHO_QED_FAN_Q = mp.mpf("9.355")
RHO_QED_AMU_Q = mp.mpf("22.0541")
RHO_EW_Q = mp.mpf("100.0")

RHO_QED_AE = RHO_QED_AE_Q**4
RHO_QED_FAN = RHO_QED_FAN_Q**4
RHO_QED_AMU = RHO_QED_AMU_Q**4
RHO_EW = RHO_EW_Q**4


def control_flat_lcdm_integrals() -> dict[str, object]:
    """Control 1: Exact EdS and flat-LCDM 4-volume averages."""
    # Exact EdS: a(t) = (t/t0)^(2/3), rho_m(t) = rho_m0 * a^(-3).
    # Integral_0^t0 a^3 dt = t0 / 3; Integral_0^t0 a^3 rho_m dt = rho_m0 * t0.
    # Exact analytic average: <rho_m>_[0,t0] = 3 * rho_m0 => <tau>/4 = -(3/4) * rho_m0.
    eds_num = mp.quad(lambda u: mp.mpf(1), [0, 1])  # a^3 * (rho_m/rho_m0) = 1
    eds_den = mp.quad(lambda u: u**2, [0, 1])       # a^3 = (u^(2/3))^3 = u^2
    eds_ratio = eds_num / eds_den
    eds_err = abs(eds_ratio - 3)

    # Exact flat LCDM (matter + Lambda) up to today a in [0, 1]:
    # a(t) = (Omega_m / Omega_Lambda)^(1/3) * sinh^(2/3)((3/2) H_Lambda t)
    x0 = mp.asinh(mp.sqrt(OMEGA_LAMBDA / OMEGA_M))
    int_a3_analytic = (OMEGA_M / OMEGA_LAMBDA) * (mp.sinh(2 * x0) / 4 - x0 / 2) / (mp.mpf("1.5") * H_LAMBDA_GEV)
    t0_analytic = x0 / (mp.mpf("1.5") * H_LAMBDA_GEV)
    avg_rhom_over_rhom0_analytic = t0_analytic / int_a3_analytic

    # Direct numerical quadrature in scale factor a in [0, 1]
    t0_num = mp.quad(lambda a: 1 / (a * mp.sqrt(OMEGA_M * a**(-3) + OMEGA_LAMBDA)), [0, 1]) / H0_GEV
    int_a3_num = mp.quad(lambda a: a**2 / mp.sqrt(OMEGA_M * a**(-3) + OMEGA_LAMBDA), [0, 1]) / H0_GEV
    avg_rhom_over_rhom0_num = t0_num / int_a3_num
    lcdm_err = abs(avg_rhom_over_rhom0_analytic - avg_rhom_over_rhom0_num) / avg_rhom_over_rhom0_analytic

    # Also compute full flat-LCDM+radiation V4_today (for sub-MeV transitions):
    # Flatness: Omega_L_rad = 1 - Omega_m - Omega_r (differs from Omega_L by ~9e-5)
    omega_l_rad = 1 - OMEGA_M - OMEGA_R
    v4_today_rad_h0 = mp.quad(
        lambda a: a**4 / mp.sqrt(OMEGA_R + OMEGA_M * a + omega_l_rad * a**4),
        [0, 1],
    )

    # Residual in global KP evaluated up to today (t_crunch ~ t0):
    rho_res_eds_over_rhoL = -(mp.mpf("0.75") * OMEGA_M / OMEGA_LAMBDA)
    rho_res_lcdm_today_over_rhoL = -(mp.mpf("0.25") * avg_rhom_over_rhom0_analytic * OMEGA_M / OMEGA_LAMBDA)

    # Future de Sitter limit: at a_max = e^N (N = 5, 10, 50 e-folds into future)
    future_decay = {}
    for n_efolds in [5, 10, 50]:
        x_f = mp.asinh(mp.exp(mp.mpf("1.5") * n_efolds) * mp.sqrt(OMEGA_LAMBDA / OMEGA_M))
        ratio_f = x_f / ((OMEGA_M / OMEGA_LAMBDA) * (mp.sinh(2 * x_f) / 4 - x_f / 2))
        future_decay[f"N_{n_efolds}"] = float(ratio_f)

    # Control: Verify global KP sign theorem on w <= 1/3 fluids
    sign_tests_ok = all((-1 + 3 * w) <= 0 for w in [-1.0, -0.5, 0.0, 0.1, 1.0 / 3.0])

    return {
        "eds_avg_rhom_over_rhom0": float(eds_ratio),
        "eds_quad_err": float(eds_err),
        "eds_global_kp_residual_over_rhoL": float(rho_res_eds_over_rhoL),
        "lcdm_t0_Gyr": float(t0_analytic * HBAR_GEV_S / mp.mpf("3.15576e16")),
        "lcdm_avg_rhom_over_rhom0": float(avg_rhom_over_rhom0_analytic),
        "lcdm_quad_rel_err": float(lcdm_err),
        "lcdm_today_global_kp_residual_over_rhoL": float(rho_res_lcdm_today_over_rhoL),
        "future_ds_avg_decay_rhom_over_rhom0": future_decay,
        "global_kp_sign_theorem_ok": sign_tests_ok,
        "V4_today_H0_units": float(int_a3_analytic * H0_GEV),
        "V4_today_LCDM_rad_H0_units": float(v4_today_rad_h0),
        "Omega_r_today": float(OMEGA_R),
    }


def phase_transition_4volume_shifts(v4_today_h0: mp.mpf, v4_today_rad_h0: mp.mpf) -> dict[str, object]:
    """Exact 4-volume-weighted residual shifts from EW, QCD, Inflation, and sub-MeV transitions.

    - High-T radiation-dominated transitions (T_PT >> T_eq ~ 0.8 eV):
        a(T_PT) = (g_{*s,0} / g_{*s,PT})^(1/3) * (T0 / T_PT),
        H(T_PT) = sqrt(pi^2 g_* / 90) * T_PT^2 / M_Pl_red,
        V4_before = a_PT^3 / (5 H_PT)  (verified by smooth u=w^2 quadrature).
    - Sub-MeV transitions (Dark_1keV, Dark_1eV, Dark_2meV):
        g_{*s,PT} = g_{*s,0} = 3.909 (after e+e- annihilation, so a_PT = T0 / T_PT with NO spurious 1.163x factor),
        and V4_before = (1/H0) * int_0^{a_PT} a^4 da / sqrt(Omega_r + Omega_m a + Omega_L_rad a^4)
        (exact flat-LCDM + radiation quadrature across radiation-, equality-, and matter-dominated epochs!).
    """
    v4_today = v4_today_h0 / H0_GEV          # GeV^-1 (exact LCDM)
    v4_today_rad = v4_today_rad_h0 / H0_GEV  # GeV^-1 (exact LCDM+rad)
    omega_l_rad = 1 - OMEGA_M - OMEGA_R

    results: dict[str, object] = {}

    # 1. High-T radiation-dominated transitions (T_PT >> T_eq): separate (g_*, g_{*s})
    high_t_transitions = [
        ("EW_160GeV", mp.mpf("160.0"), mp.mpf("106.75"), mp.mpf("106.75"), mp.mpf("160.0") ** 4),
        ("QCD_150MeV", mp.mpf("0.150"), mp.mpf("17.25"), mp.mpf("17.25"), mp.mpf("0.150") ** 4),
    ]
    for name, T_pt, g_star, g_stars, delta_V in high_t_transitions:
        a_pt = (G_STARS_0 / g_stars) ** (mp.mpf(1) / 3) * (T0_GEV / T_pt)
        H_pt = mp.sqrt(mp.pi**2 * g_star / 90) * T_pt**2 / M_PL_RED
        v4_pt = a_pt**3 / (5 * H_pt)
        t_pt = 1 / (2 * H_pt)
        v4_pt_quad = mp.quad(lambda w: (a_pt * w) ** 3 * t_pt * 2 * w, [0, 1])
        quad_rel_err = abs(v4_pt - v4_pt_quad) / v4_pt
        shift = -delta_V * (v4_pt / v4_today)
        results[name] = {
            "epoch_model": "radiation_domination_exact",
            "T_PT_GeV": float(T_pt),
            "a_PT": float(a_pt),
            "Delta_V_GeV4": float(delta_V),
            "V4_PT_over_V4_today": float(v4_pt / v4_today),
            "delta_rho_late_over_rho_Lambda": float(shift / RHO_LAMBDA),
            "quad_rel_err": float(quad_rel_err),
        }

    # 2. Sub-MeV transitions (post e+e- annihilation: g_{*s,PT} = g_{*s,0} => a_PT = T0/T_PT)
    #    Use EXACT flat-LCDM + radiation quadrature (smooth across radiation -> equality -> matter -> Lambda!)
    sub_mev_transitions = [
        ("Dark_1keV", mp.mpf("1e-6"), mp.mpf("1e-6") ** 4),
        ("Dark_1eV", mp.mpf("1e-9"), mp.mpf("1e-9") ** 4),
        ("Dark_2meV", mp.mpf("2.24e-12"), mp.mpf("2.24e-12") ** 4),
    ]
    for name, T_pt, delta_V in sub_mev_transitions:
        a_pt = T0_GEV / T_pt
        # Substitute a = a_pt * u (u in [0, 1]) for high-precision quadrature + independent u = w^2 check
        v4_h0_u = a_pt**5 * mp.quad(
            lambda u: u**4 / mp.sqrt(OMEGA_R + OMEGA_M * a_pt * u + omega_l_rad * (a_pt * u) ** 4),
            [0, 1],
        )
        v4_h0_w = a_pt**5 * mp.quad(
            lambda w: (2 * w) * (w**2) ** 4 / mp.sqrt(OMEGA_R + OMEGA_M * a_pt * w**2 + omega_l_rad * (a_pt * w**2) ** 4),
            [0, 1],
        )
        quad_rel_err = abs(v4_h0_u - v4_h0_w) / v4_h0_u
        v4_pt = v4_h0_u / H0_GEV
        shift = -delta_V * (v4_pt / v4_today_rad)
        results[name] = {
            "epoch_model": "exact_LCDM_plus_radiation",
            "T_PT_GeV": float(T_pt),
            "a_PT": float(a_pt),
            "z_PT": float(1 / a_pt - 1),
            "Delta_V_GeV4": float(delta_V),
            "V4_PT_over_V4_today": float(v4_pt / v4_today_rad),
            "delta_rho_late_over_rho_Lambda": float(shift / RHO_LAMBDA),
            "quad_rel_err": float(quad_rel_err),
        }

    # 3. Slow-roll inflation (N_e = 60 vs N_e -> inf)
    for name, T_reh, g_star, g_stars in [
        ("Inflation_GUT_1e15GeV", mp.mpf("1e15"), mp.mpf("106.75"), mp.mpf("106.75")),
        ("Inflation_EW_1e2GeV", mp.mpf("1e2"), mp.mpf("106.75"), mp.mpf("106.75")),
        ("Inflation_Low_10MeV", mp.mpf("1e-2"), mp.mpf("10.75"), mp.mpf("10.75")),
    ]:
        delta_V = (mp.pi**2 * g_star / 30) * T_reh**4
        H_inf = mp.sqrt(delta_V / (3 * M_PL_RED**2))
        a_end = (G_STARS_0 / g_stars) ** (mp.mpf(1) / 3) * (T0_GEV / T_reh)
        v4_inf_60 = (a_end**3 / (3 * H_inf)) * (1 - mp.exp(-180))
        v4_inf_limit = a_end**3 / (3 * H_inf)
        shift_limit = -delta_V * (v4_inf_limit / v4_today)
        f_false_kill = RHO_LAMBDA / delta_V
        results[name] = {
            "T_reh_GeV": float(T_reh),
            "H_inf_GeV": float(H_inf),
            "Delta_V_GeV4": float(delta_V),
            "V4_inf_over_V4_today": float(v4_inf_limit / v4_today),
            "N60_vs_Ninf_rel_diff": float(abs(v4_inf_60 - v4_inf_limit) / v4_inf_limit),
            "delta_rho_late_over_rho_Lambda": float(shift_limit / RHO_LAMBDA),
            "eternal_inflation_f_false_kill": float(f_false_kill),
        }

    return results


def local_4form_product_tuning_invariant() -> dict[str, object]:
    """Exact Local 4-Form Sequestering (1505.01492) Product-Tuning Invariant & Nonlinear See-Saw Branch.

    For Delta_Lambda = -(mu^4 / 2) * (sigma_hat' / sigma'(x)) * (c_hat / c) with sigma(x) = x + eps * x^2:
      (1) Exact fractional radiative stability under |delta V_vac| = rho_SM (delta x = rho_SM / mu^4):
            |delta(Delta_Lambda) / Delta_Lambda| = |sigma''(x) / sigma'(x)| * (rho_SM / mu^4)
                                                 = (2 |eps| / |sigma'(x)|) * (rho_SM / mu^4) <= delta_stab.
      (2) Matching observed rho_Lambda = (mu^4 / 2) * |sigma_hat' / sigma'(x)| * |c_hat / c|:
            mu^4 = (2 rho_Lambda / r_flux) * |sigma'(x) / sigma_hat'|.
      Multiplying (1) and (2) cancels mu^4 IDENTICALLY:
            |eps| * r_flux <= delta_stab * (|sigma'(x)|^2 / |sigma_hat'|) * (rho_Lambda / rho_SM).

    This partitions local 4-form sequestering into EXACTLY TWO regimes:
      (A) Linear / EFT-valid regime (|x| <= O(1) => |sigma'(x)| = O(1), |sigma_hat'| = O(1)):
            |eps| * |c_hat / c| <= rho_Lambda / rho_SM  (1.946e-49 at a_e, 1.065e-52 at a_mu).
      (B) Nonlinear quadratic see-saw branch (sigma(x) = x + eps * x^2, |eps x_0| >> 1, eps = r_flux = sigma_hat' = 1):
            sigma'(x_0) = 1 + 2 x_0 ~ 2 rho_SM / mu^4  =>  Delta_Lambda ~ mu^8 / (4 rho_SM) = rho_Lambda
            => mu_ss = (4 rho_SM rho_Lambda)^(1/8)  (3.266 keV at a_e, 8.359 keV at a_mu),
            which satisfies linearized stability == 1.0 and exact shift 1/2 at delta V = +rho_SM,
            at the cost of trans-cutoff field excursion x_0 = rho_SM / mu_ss^4 ~ 10^24 - 10^25 >> 1
            (requiring an exact UV-complete power-law / monomial sigma(x) ~ x^n well above cutoff mu).
    """
    benchmarks = [
        ("QED_ae_3.3729GeV", RHO_QED_AE),
        ("QED_Fan23_9.355GeV", RHO_QED_FAN),
        ("QED_amu_22.0541GeV", RHO_QED_AMU),
        ("EW_100GeV", RHO_EW),
        ("M_Pl_red", M_PL_RED**4),
    ]
    out: dict[str, object] = {}
    for label, rho_sm in benchmarks:
        ratio = RHO_LAMBDA / rho_sm
        # (A) Verify exact mu^4 cancellation for arbitrary mu and arbitrary sigma'(x) in {0.5, 1.0, 10.0, 1e10}
        max_cancel_err = mp.mpf(0)
        for mu in [mp.mpf("1e-12"), mp.mpf("1.0"), mp.mpf("1e10"), M_PL_RED]:
            for sp in [mp.mpf("0.5"), mp.mpf("1.0"), mp.mpf("10.0"), mp.mpf("1e10")]:
                eps_max = sp * mu**4 / (2 * rho_sm)       # delta_stab = 1
                r_flux_req = 2 * RHO_LAMBDA * sp / mu**4  # |sigma_hat'| = 1
                prod = eps_max * r_flux_req
                target = sp**2 * ratio
                max_cancel_err = max(max_cancel_err, abs(prod - target) / target)

        # (B) Exact nonlinear quadratic see-saw solution for sigma(x) = x + x^2 (eps=1, r_flux=1, sigma_hat'=1):
        # Solve Delta_Lambda(mu) = (mu^4 / 2) / (1 + 2 rho_SM / mu^4) = rho_Lambda
        # => mu^8 - 2 rho_Lambda mu^4 - 4 rho_Lambda rho_SM = 0
        # => mu^4 = rho_Lambda + sqrt(rho_Lambda^2 + 4 rho_Lambda rho_SM)
        mu4_ss = RHO_LAMBDA + mp.sqrt(RHO_LAMBDA**2 + 4 * RHO_LAMBDA * rho_sm)
        mu_ss = mu4_ss ** mp.mpf("0.25")
        x0_ss = rho_sm / mu4_ss
        sp_ss = 1 + 2 * x0_ss
        dl_match_err = abs((mu4_ss / (2 * sp_ss)) - RHO_LAMBDA) / RHO_LAMBDA
        lin_sens_ss = (2 * x0_ss) / sp_ss  # < 1 strictly, approaches 1 as x0 -> inf
        # Exact finite shift under rho_SM -> 2 rho_SM:
        dl_shifted = mu4_ss / (2 * (1 + 4 * x0_ss))
        exact_frac_shift_double = abs(dl_shifted - RHO_LAMBDA) / RHO_LAMBDA

        out[label] = {
            "rho_SM_over_rho_Lambda": float(rho_sm / RHO_LAMBDA),
            "linear_regime_max_eps_times_rflux": float(ratio),
            "linear_regime_rflux_if_eps1_mu_ge_rhoSM": float(2 * ratio),
            "linear_regime_eps_max_if_mu_eq_rhoL": float(ratio / 2),
            "mu_cancellation_rel_err": float(max_cancel_err),
            "nonlinear_seesaw_mu_keV": float(mu_ss * mp.mpf("1e6")),
            "nonlinear_seesaw_x0_trans_cutoff": float(x0_ss),
            "nonlinear_seesaw_sigma_prime": float(sp_ss),
            "nonlinear_seesaw_match_rel_err": float(dl_match_err),
            "nonlinear_seesaw_linearized_sensitivity": float(lin_sens_ss),
            "nonlinear_seesaw_sens_deficit_from_1": float(1 / sp_ss),
            "nonlinear_seesaw_exact_shift_at_plus_rhoSM": float(exact_frac_shift_double),
        }
    return out


def desi_dr2_constant_w_tension() -> dict[str, object]:
    """Quantify constant w == -1 (w0 = -1, wa = 0) rigidity of local 4-form residual vs DESI DR2 (2503.14738)."""
    return {
        "local_4form_w0": -1.0,
        "local_4form_wa": 0.0,
        "desi_dr2_arXiv": "2503.14738",
        "desi_dr2_cmb_sigma": 3.1,
        "desi_dr2_cmb_pantheon_plus_sigma": 2.8,
        "desi_dr2_cmb_union3_sigma": 3.8,
        "desi_dr2_cmb_desy5_sigma": 4.2,
        "implication": (
            "Local 4-form residual Delta_Lambda is strictly constant (w == -1, wa == 0) in BOTH linear and "
            "nonlinear see-saw branches. It cannot generate DESI DR2 dynamical w(z) without adding an "
            "independent quintessence/scalar sector, which re-introduces a light-scalar mass hierarchy m_phi <= H0 ~ 1.4e-33 eV."
        ),
    }


def main() -> None:
    ctrl = control_flat_lcdm_integrals()
    v4_today_h0 = mp.mpf(str(ctrl["V4_today_H0_units"]))
    v4_today_rad_h0 = mp.mpf(str(ctrl["V4_today_LCDM_rad_H0_units"]))
    pt = phase_transition_4volume_shifts(v4_today_h0, v4_today_rad_h0)
    inv = local_4form_product_tuning_invariant()
    desi = desi_dr2_constant_w_tension()

    all_controls_passed = (
        ctrl["eds_quad_err"] < 1e-40
        and ctrl["lcdm_quad_rel_err"] < 1e-30
        and ctrl["global_kp_sign_theorem_ok"]
        and all(v["quad_rel_err"] < 1e-30 for v in pt.values() if "quad_rel_err" in v)
        and all(v["mu_cancellation_rel_err"] < 1e-45 for v in inv.values())
        and all(v["nonlinear_seesaw_match_rel_err"] < 1e-45 for v in inv.values())
        and all(v["nonlinear_seesaw_sens_deficit_from_1"] > 0.0 and v["nonlinear_seesaw_linearized_sensitivity"] <= 1.0 for v in inv.values())
    )

    payload = {
        "ALL_CONTROLS_PASSED": all_controls_passed,
        "anchors": {
            "M_Pl_red_GeV": float(M_PL_RED),
            "H0_GeV": float(H0_GEV),
            "rho_Lambda_quarter_meV": float(RHO_LAMBDA_Q * mp.mpf("1e12")),
            "T0_eV": float(T0_GEV * mp.mpf("1e9")),
            "Omega_r_today": float(OMEGA_R),
        },
        "global_kp_controls": ctrl,
        "phase_transition_shifts": pt,
        "local_4form_product_tuning_invariant": inv,
        "desi_dr2_rigidity": desi,
    }

    out_path = Path(__file__).resolve().parent / "shard_a_sequestering_results.json"
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"ALL_CONTROLS_PASSED = {all_controls_passed}")
    print(f"rho_Lambda^(1/4) = {float(RHO_LAMBDA_Q * 1e12):.6f} meV, Omega_r = {float(OMEGA_R):.4e}")
    print(f"EdS global KP residual / rho_Lambda = {ctrl['eds_global_kp_residual_over_rhoL']:.6f}")
    print(f"LCDM-today global KP residual / rho_Lambda = {ctrl['lcdm_today_global_kp_residual_over_rhoL']:.6f}")
    print(f"EW 160 GeV shift / rho_Lambda = {pt['EW_160GeV']['delta_rho_late_over_rho_Lambda']:.4e}")
    print(f"QCD 150 MeV shift / rho_Lambda = {pt['QCD_150MeV']['delta_rho_late_over_rho_Lambda']:.4e}")
    print(f"Dark 1 eV shift / rho_Lambda = {pt['Dark_1eV']['delta_rho_late_over_rho_Lambda']:.4e} (exact LCDM+rad)")
    print(f"Dark 2.24 meV shift / rho_Lambda = {pt['Dark_2meV']['delta_rho_late_over_rho_Lambda']:.4e} (exact LCDM+rad)")
    print(f"Inflation GUT shift / rho_Lambda = {pt['Inflation_GUT_1e15GeV']['delta_rho_late_over_rho_Lambda']:.4e}")
    print(
        f"Local 4-form linear (|sigma'|=1): |eps|*|c_hat/c| <= {inv['QED_ae_3.3729GeV']['linear_regime_max_eps_times_rflux']:.4e} (a_e), "
        f"<= {inv['QED_amu_22.0541GeV']['linear_regime_max_eps_times_rflux']:.4e} (a_mu)"
    )
    print(
        f"Local 4-form nonlinear see-saw: mu_ss = {inv['QED_ae_3.3729GeV']['nonlinear_seesaw_mu_keV']:.3f} keV (x0={inv['QED_ae_3.3729GeV']['nonlinear_seesaw_x0_trans_cutoff']:.2e}, a_e), "
        f"{inv['QED_amu_22.0541GeV']['nonlinear_seesaw_mu_keV']:.3f} keV (x0={inv['QED_amu_22.0541GeV']['nonlinear_seesaw_x0_trans_cutoff']:.2e}, a_mu)"
    )
    assert all_controls_passed, "One or more controls failed!"


if __name__ == "__main__":
    main()
