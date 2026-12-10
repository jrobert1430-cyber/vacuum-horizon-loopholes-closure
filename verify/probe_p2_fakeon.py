#!/usr/bin/env python3
"""
Wave 4 Surviving-Window Opening Probe (M6):
Quantitative test of super-unitary p=2 Lee-Wick / fakeon degravitation
(L_deg = 736.4 AU at QED a_e floor) and general integer p >= 2 against:
  1. Solar System ephemerides (Saturn Cassini / INPOP21a / Mars / Neptune)
  2. Gaia DR3 wide binaries (1,000-30,000 AU), Oort cloud & Proxima Centauri
  3. Binary pulsars (Hulse-Taylor / Double Pulsar static + pole structure)
  4. Milky Way disk (8 kpc), galaxy clusters (1 Mpc), BAO (100 Mpc), LVK GWs (40-500 Mpc)
  5. Universal Rational Vainshtein Collapse (q=3, q=1+2p=5, and max(r_s, L_deg) ceiling)

Zero frontier calls; deterministic mpmath + scipy cross-verified.
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import mpmath as mp
from scipy import integrate, optimize

mp.mp.dps = 50

# Fundamental CODATA 2022 / Planck 2018 / IAU constants (matching certified G2)
HBAR_C_EV_M = mp.mpf("1.973269804e-7")       # eV * m
AU_M = mp.mpf("1.495978707e11")              # m
PC_M = mp.mpf("3.0856775814913673e16")       # m
YR_S = mp.mpf("31557600")                    # Julian year
RAD_TO_MAS = mp.mpf("206264806.24709636")    # mas / rad
C_LIGHT = mp.mpf("299792458")                # m / s
G_MSUN = mp.mpf("1.3271244e20")              # m^3 / s^2
RS_SUN_M = 2 * G_MSUN / (C_LIGHT ** 2)       # 2953.25008 m

# Certified G2 anchors (from REPORT_G2.md / shard_b_lvk_vainshtein.py)
M_PL_RED_EV = mp.mpf("2.4353232e27")         # eV
RHO_LAMBDA_14_EV = mp.mpf("2.240120e-3")     # eV
RHO_LAMBDA = RHO_LAMBDA_14_EV ** 4           # eV^4
H_LAMBDA_EV = mp.sqrt(RHO_LAMBDA / (3 * M_PL_RED_EV ** 2))
H_LAMBDA_INV_M = HBAR_C_EV_M / H_LAMBDA_EV

RHO_SM_AE_14_EV = mp.mpf("3.3729e9")         # eV (Pillar C2 QED a_e)
RHO_SM_FAN_14_EV = mp.mpf("9.355e9")         # eV (Fan '23 a_e)
RHO_SM_AMU_14_EV = mp.mpf("22.0541e9")       # eV (QED a_mu)


def l_deg_m(rho_sm_14_ev: mp.mpf, p: float) -> mp.mpf:
    """Exact degravitation screening length L_deg = H_Lambda^-1 * (rho_Lambda / (rho_SM - rho_Lambda))^(1/(2p))."""
    ratio = RHO_LAMBDA / (rho_sm_14_ev ** 4 - RHO_LAMBDA)
    return H_LAMBDA_INV_M * (ratio ** (mp.mpf(1) / (2 * mp.mpf(p))))


def force_ratio_p2(r_over_l: mp.mpf) -> mp.mpf:
    """Exact static force ratio F_2(r) / F_N(r) for D_2(k^2) = k^2 / (k^4 + m_g^4)."""
    u = r_over_l / mp.sqrt(2)
    return mp.e ** (-u) * (mp.cos(u) + u * (mp.cos(u) + mp.sin(u)))


def potential_ratio_p2(r_over_l: mp.mpf) -> mp.mpf:
    """Exact static potential ratio V_2(r) / V_N(r) = exp(-u) cos(u), u = r/(sqrt(2) L)."""
    u = r_over_l / mp.sqrt(2)
    return mp.e ** (-u) * mp.cos(u)


def verify_fourier_control() -> dict:
    """Control 1: Direct numerical 3D Fourier integral vs exact closed-form V_2(r) & F_2(r).
    3D FT of D_2(k^2) = k^2 / (k^4 + m_g^4):
      V_2(r)/V_N(r) = (2/pi) * int_0^inf dk (k^3 * sin(k*x)) / (k^4 + 1)
                    = 1 - (2/pi) * int_0^inf dk sin(k*x) / (k * (k^4 + 1))   [exact identity]
    """
    errors = []
    for x_val in [0.05, 0.25, 1.0, 2.5, 4.0]:
        def sub_integrand(k: float) -> float:
            if k == 0.0:
                return (2.0 / math.pi) * x_val
            return (2.0 / math.pi) * math.sin(k * x_val) / (k * (k ** 4 + 1.0))

        i1, _ = integrate.quad(sub_integrand, 0.0, 20.0, limit=300, epsabs=1e-14, epsrel=1e-13)
        i2, _ = integrate.quad(lambda k: (2.0 / math.pi) / (k * (k ** 4 + 1.0)), 20.0, math.inf, weight="sin", wvar=x_val, limit=300, epsabs=1e-14, epsrel=1e-13)
        v_num = 1.0 - (i1 + i2)
        v_exact = float(potential_ratio_p2(mp.mpf(x_val)))
        errors.append({"x": x_val, "v_num": v_num, "v_exact": v_exact, "abs_err": abs(v_num - v_exact)})

    # Also verify exact derivative: F_2/F_N = V_2/V_N - x * d/dx(V_2/V_N)
    deriv_errs = []
    for x_val in [0.01, 0.1, 1.0, 3.0]:
        x = mp.mpf(x_val)
        dv_dx = mp.diff(potential_ratio_p2, x)
        f_from_v = potential_ratio_p2(x) - x * dv_dx
        f_closed = force_ratio_p2(x)
        deriv_errs.append(float(abs(f_from_v - f_closed)))

    # Verify small-x Taylor expansion: F_2/F_N = 1 - x^3/(3*sqrt(2)) + x^4/8 + O(x^5)
    x_small = mp.mpf("1e-3")
    f_exact_small = force_ratio_p2(x_small)
    f_taylor = 1 - (x_small ** 3) / (3 * mp.sqrt(2)) + (x_small ** 4) / 8
    taylor_err = float(abs(f_exact_small - f_taylor))

    return {
        "max_fourier_abs_err": max(e["abs_err"] for e in errors),
        "max_deriv_err": max(deriv_errs),
        "small_x_taylor_err_at_1e-3": taylor_err,
        "all_passed": max(e["abs_err"] for e in errors) < 1e-11 and max(deriv_errs) < 1e-30 and taylor_err < 1e-14,
    }


def exact_perihelion_precession_mas_cy(a_au: float, e: float, l_deg_au: float) -> dict:
    """
    Compute anomalous perihelion precession (mas/century) for a planet of semi-major axis a_au
    and eccentricity e under exact static force F_2(r) = F_N(r) * force_ratio_p2(r/L_deg).
    Uses exact Gauss perturbation equation integrated over true anomaly f in [0, 2*pi]:
      delta_omega_orbit = int_0^{2*pi} df * [ - (delta_a_r / a_N) * (cos f / e) ]
      Wait: exact Gauss equation for radial perturbation delta_a_r:
        d(omega)/df = -(r^2 / (G M e)) * cos(f) * delta_a_r = -(1/e) * cos(f) * (delta_F / F_N)
      Check on standard Hookean control delta_a_r = +K r (delta_F/F_N = -K r^3 / (GM)):
        p = a(1-e^2), r = p/(1+e cos f).
        delta_omega = (K p^3 / (GM e)) int_0^{2pi} cos f / (1+e cos f)^3 df
        int_0^{2pi} cos f / (1+e cos f)^3 df = -3 pi e / (1-e^2)^(5/2)  (wait: check sign!)
        Let's verify sign: for outward repulsive force delta_F > 0 => delta_a_r = +K r > 0 =>
        delta_F/F_N = delta_a_r / (-GM/r^2) = -K r^3 / (GM) < 0.
        In Gauss eq: d(omega)/dt = -(1/(e)) * sqrt(p/(GM)) * cos(f) * delta_a_r;
        with dt/df = r^2 / sqrt(GM p):
        d(omega)/df = -(r^2 / (GM e)) * cos(f) * delta_a_r.
        With delta_a_r = +K r: d(omega)/df = -(K / (GM e)) * r^3 * cos(f).
        Since int_0^{2pi} cos f / (1+e cos f)^3 df = -3 pi e / (1-e^2)^(5/2),
        delta_omega_orbit = +3 pi K a^3 sqrt(1-e^2) / (GM) > 0 (prograde precession)!
        Wait: check textbook de Sitter / cosmological constant result:
        a_Lambda = +(Lambda c^2 / 3) r => delta_omega_orbit = +pi Lambda c^2 a^3 sqrt(1-e^2) / (GM)
        Matches 3 * (Lambda c^2 / 3) = Lambda c^2! EXACT!
    """
    a_m = a_au * float(AU_M)
    p_au = a_au * (1.0 - e ** 2)
    T_s = 2.0 * math.pi * math.sqrt((a_m ** 3) / float(G_MSUN))
    orbits_per_century = (100.0 * float(YR_S)) / T_s

    def integrand(f: float) -> float:
        r_au = p_au / (1.0 + e * math.cos(f))
        # F_2/F_N < 1 means inward pull is WEAKER => outward radial perturbation delta_a_r = +(1 - F_2/F_N) * GM/r^2
        frac_outward = 1.0 - float(force_ratio_p2(mp.mpf(r_au) / mp.mpf(l_deg_au)))
        return -(math.cos(f) / e) * frac_outward

    domega_rad_per_orbit, err = integrate.quad(integrand, 0.0, 2.0 * math.pi, limit=200, epsabs=1e-14, epsrel=1e-12)
    # Analytical Hookean leading-order formula:
    # frac_outward = (r/L)^3 / (3*sqrt(2)) => K = GM / (3*sqrt(2)*L^3)
    # domega_orbit = +3*pi * (1/(3*sqrt(2))) * (a/L)^3 * sqrt(1-e^2) = (pi / sqrt(2)) * (a/L)^3 * sqrt(1-e^2)
    domega_analytic_orbit = (math.pi / math.sqrt(2.0)) * ((a_au / l_deg_au) ** 3) * math.sqrt(1.0 - e ** 2)

    dot_omega_mas_cy = domega_rad_per_orbit * orbits_per_century * float(RAD_TO_MAS)
    dot_omega_analytic_mas_cy = domega_analytic_orbit * orbits_per_century * float(RAD_TO_MAS)
    return {
        "a_au": a_au,
        "e": e,
        "T_yr": T_s / float(YR_S),
        "frac_force_dev_at_a": float(1 - force_ratio_p2(mp.mpf(a_au) / mp.mpf(l_deg_au))),
        "dot_omega_exact_mas_cy": dot_omega_mas_cy,
        "dot_omega_analytic_mas_cy": dot_omega_analytic_mas_cy,
        "rel_diff_exact_vs_hookean": abs(dot_omega_mas_cy - dot_omega_analytic_mas_cy) / max(abs(dot_omega_mas_cy), 1e-30),
    }


def main() -> None:
    out_dir = Path(__file__).resolve().parent
    out_dir.mkdir(parents=True, exist_ok=True)

    fourier_ctrl = verify_fourier_control()

    # Exact L_deg for p=2,3,4,... across QED floors
    l_p2_ae_m = l_deg_m(RHO_SM_AE_14_EV, 2)
    l_p2_ae_au = l_p2_ae_m / AU_M
    l_p2_fan_au = l_deg_m(RHO_SM_FAN_14_EV, 2) / AU_M
    l_p2_amu_au = l_deg_m(RHO_SM_AMU_14_EV, 2) / AU_M
    m_g_p2_ae_ev = HBAR_C_EV_M / l_p2_ae_m

    # Exact repulsive zero-crossing of F_2(r) = 0
    u_zero = optimize.brentq(lambda u: math.cos(u) + u * (math.cos(u) + math.sin(u)), 1.5, 2.5, xtol=1e-14)
    r_zero_over_l = math.sqrt(2.0) * u_zero
    r_zero_au = r_zero_over_l * float(l_p2_ae_au)

    # 1. Solar System planets against published ephemeris bounds (Pitjeva & Pitjev 2013; INPOP19a/21a Fienga et al. 2020/2023)
    planets = [
        ("Mercury", 0.387098, 0.205630, 3.0, "Pitjeva 2013 / MESSENGER (~3 mas/cy)"),
        ("Earth", 1.000001, 0.016709, 0.2, "Pitjeva 2013 (~0.2 mas/cy)"),
        ("Mars", 1.523679, 0.093405, 0.04, "Pitjeva 2013 / MRO (~0.04 mas/cy)"),
        ("Jupiter", 5.2044, 0.0489, 24.0, "Pitjeva 2013 (~24 mas/cy)"),
        ("Saturn", 9.5826, 0.0565, 0.47, "Cassini / Pitjeva 2013 & INPOP19a (~0.47 mas/cy, conservative 2.0 mas/cy)"),
        ("Uranus", 19.2184, 0.0463, 50.0, "Outer-planet ephemerides (~50 mas/cy)"),
        ("Neptune", 30.1104, 0.0095, 100.0, "Outer-planet ephemerides (~100 mas/cy)"),
    ]
    solar_results = []
    for name, a_au, e, bound_mas_cy, ref in planets:
        res = exact_perihelion_precession_mas_cy(a_au, e, float(l_p2_ae_au))
        res["planet"] = name
        res["bound_mas_cy"] = bound_mas_cy
        res["ref"] = ref
        res["violation_factor"] = abs(res["dot_omega_exact_mas_cy"]) / bound_mas_cy
        # Required L_deg to satisfy this planet's bound:
        res["min_l_deg_au_required"] = float(l_p2_ae_au) * (res["violation_factor"] ** (1.0 / 3.0))
        solar_results.append(res)

    # 2. Gaia DR3 Wide Binaries / Proxima Centauri / Oort Cloud
    wb_scales_au = [500.0, 736.4, 1000.0, 1500.0, 2000.0, r_zero_au, 3000.0, 5000.0, 10000.0, 13000.0]
    wide_binary_profile = []
    for r_au in wb_scales_au:
        fr = float(force_ratio_p2(mp.mpf(r_au) / l_p2_ae_au))
        vr = float(potential_ratio_p2(mp.mpf(r_au) / l_p2_ae_au))
        wide_binary_profile.append({"r_au": r_au, "F2_over_FN": fr, "V2_over_VN": vr, "attractive": fr > 0})

    # Gaia DR3 wide-binary bound: Banik et al. (2024, MNRAS 527, 4573) / Pittordis & Sutherland (2023)
    # verify Newtonian gravity to within ~10-20% out to r ~ 10,000-20,000 AU (zero repulsive cutoff).
    # For |1 - F_2/F_N| <= 0.20 at r = 10,000 AU => r / L <= (0.20 * 3*sqrt(2))^(1/3) = 0.947 => L >= 10,560 AU
    u_20pct = optimize.brentq(lambda x: 1.0 - float(force_ratio_p2(mp.mpf(x))) - 0.20, 0.01, 2.0)
    min_l_wide_binary_au = 10000.0 / u_20pct

    # 3. Binary Pulsars (Hulse-Taylor PSR B1913+16, Double Pulsar PSR J0737-3039)
    # Static orbital size a ~ 1.95e9 m (~0.013 AU) => (a/L)^3 ~ 5.5e-15 (negligible static shift!)
    # Double pulsar a ~ 8.8e8 m (~0.0059 AU) => (a/L)^3 ~ 5.1e-16 (negligible static shift!)
    # HOWEVER: D_2(k^2) = k^2/(k^4 + m_g^4) has NO massless pole at k^2 = 0 (D_2(0) = 0);
    # the orbital GW frequency is f_GW = 2 / P_b:
    #   Hulse-Taylor: P_b = 27907 s => f_GW = 7.167e-5 Hz => E_GW = h f = 2.964e-19 eV
    #   Double Pulsar: P_b = 8834 s => f_GW = 2.264e-4 Hz => E_GW = h f = 9.363e-19 eV
    # Compare E_GW to m_g(p=2, a_e) = 1.791e-21 eV: E_GW / m_g = 165 (Hulse-Taylor) / 523 (Double Pulsar).
    # Still UV relative to m_g (k^4 >> m_g^4 by 10^9), so local quadrupole power differs by O((m_g/E_GW)^4) ~ 1e-9,
    # UNLESS Anselmi fakeon projection removes asymptotic on-shell gravitons completely (killing all GW emission!).
    e_gw_ht_ev = mp.mpf("4.135667696e-15") * (mp.mpf(2) / mp.mpf("27907"))
    e_gw_dp_ev = mp.mpf("4.135667696e-15") * (mp.mpf(2) / mp.mpf("8834"))
    pulsar_summary = {
        "hulse_taylor_a_au": 1.95e9 / float(AU_M),
        "hulse_taylor_static_dF_over_F": float(1 - force_ratio_p2(mp.mpf("1.95e9") / l_p2_ae_m)),
        "double_pulsar_static_dF_over_F": float(1 - force_ratio_p2(mp.mpf("8.8e8") / l_p2_ae_m)),
        "hulse_taylor_E_GW_over_mg": float(e_gw_ht_ev / m_g_p2_ae_ev),
        "double_pulsar_E_GW_over_mg": float(e_gw_dp_ev / m_g_p2_ae_ev),
        "honest_verdict": (
            "Static binary-pulsar shift is negligible (~1e-15), and E_GW/m_g ~ 165-523 so near-zone "
            "quadrupole dispersion shifts are tiny O((m_g/E_GW)^4) ~ 1e-11..1e-9 IF complex modes radiate; "
            "HOWEVER, D_2(k^2)=k^2/(k^4+m_g^4) has ZERO massless pole at k^2=0, so pure fakeon projection "
            "eliminates asymptotic physical gravitons altogether (incompatible with Hulse-Taylor/Double Pulsar orbital decay!)."
        ),
    }

    # 4. LVK Gravitational Wave Propagation (40 Mpc GW170817 and 500 Mpc GWTC-3/4)
    # For complex poles k^2 = +/- i m_g^2 => omega = sqrt(k^2 +/- i m_g^2) ~ k +/- i m_g^2/(2k)
    # Propagation over D_L incurs damping/oscillation factor xi_2 = m_g^2 * D_L / (2 * E_GW)
    e_lvk_ev = mp.mpf("4.135667696e-15") * mp.mpf("100")  # 100 Hz
    d_40mpc_ev_inv = (mp.mpf("40e6") * PC_M) / HBAR_C_EV_M
    d_500mpc_ev_inv = (mp.mpf("500e6") * PC_M) / HBAR_C_EV_M
    xi_40mpc = float((m_g_p2_ae_ev ** 2) * d_40mpc_ev_inv / (2 * e_lvk_ev))
    xi_500mpc = float((m_g_p2_ae_ev ** 2) * d_500mpc_ev_inv / (2 * e_lvk_ev))
    # Compare with LVK GWTC-3 m_g <= 1.27e-23 eV => ratio (m_g(p=2)/m_g_LVK)
    mg_ratio_lvk = float(m_g_p2_ae_ev / mp.mpf("1.27e-23"))

    # 5. Vainshtein Screening Check (Universal Rational Vainshtein Collapse Theorem)
    rs_sun_au = float(RS_SUN_M / AU_M)
    rs_mw_pc = float((mp.mpf("1e12") * RS_SUN_M) / PC_M)  # Milky Way ~ 1e12 M_sun
    rs_mw_au = float((mp.mpf("1e12") * RS_SUN_M) / AU_M)
    vainshtein_p2 = {
        "sun_rV_q3_au": (rs_sun_au * (float(l_p2_ae_au) ** 2)) ** (1.0 / 3.0),
        "sun_rV_q5_dhk_au": (rs_sun_au * (float(l_p2_ae_au) ** 4)) ** (1.0 / 5.0),
        "sun_rV_universal_max_au": max(rs_sun_au, float(l_p2_ae_au)),
        "mw_rs_pc": rs_mw_pc,
        "mw_rV_q3_pc": ((rs_mw_au * (float(l_p2_ae_au) ** 2)) ** (1.0 / 3.0)) * float(AU_M / PC_M),
        "mw_rV_q5_dhk_pc": ((rs_mw_au * (float(l_p2_ae_au) ** 4)) ** (1.0 / 5.0)) * float(AU_M / PC_M),
        "mw_rV_universal_max_pc": max(rs_mw_pc, float(l_p2_ae_m / PC_M)),
        "solar_circle_pc": 8200.0,
    }

    # 6. General Super-Unitary Integer Scaling Table (p = 1..20)
    p_table = []
    for p_val in [1, 2, 3, 4, 5, 6, 7, 10, 15, 20]:
        lm = l_deg_m(RHO_SM_AE_14_EV, p_val)
        mg_ev = HBAR_C_EV_M / lm
        p_table.append({
            "p": p_val,
            "L_deg_m": float(lm),
            "L_deg_au": float(lm / AU_M),
            "L_deg_pc": float(lm / PC_M),
            "L_deg_mpc": float(lm / (mp.mpf("1e6") * PC_M)),
            "m_g_ev": float(mg_ev),
            "clears_saturn_10au": float(lm / AU_M) > 10.0,
            "clears_wide_binaries_10kau": float(lm / AU_M) > 10000.0,
            "clears_mw_disk_10kpc": float(lm / PC_M) > 10000.0,
            "clears_clusters_1mpc": float(lm / (mp.mpf("1e6") * PC_M)) > 1.0,
            "clears_bao_100mpc": float(lm / (mp.mpf("1e6") * PC_M)) > 100.0,
            "clears_lvk_mg_1.27e-23": float(mg_ev) <= 1.27e-23,
        })

    # Minimum p needed to clear key astrophysical scales at QED a_e floor:
    ln_ratio = float(mp.log((RHO_SM_AE_14_EV ** 4 - RHO_LAMBDA) / RHO_LAMBDA))
    p_thresholds = {}
    for label, scale_m in [
        ("Saturn_linear_bound_14000_AU", 14000.0 * float(AU_M)),
        ("Gaia_wide_binaries_10kAU", 10000.0 * float(AU_M)),
        ("Milky_Way_disk_10kpc", 10000.0 * float(PC_M)),
        ("Galaxy_clusters_1Mpc", 1e6 * float(PC_M)),
        ("LVK_GWTC3_m_g_bound_1.55e16m", float(HBAR_C_EV_M / mp.mpf("1.27e-23"))),
        ("Cosmological_BAO_100Mpc", 1e8 * float(PC_M)),
    ]:
        p_req = ln_ratio / (2.0 * float(mp.log(H_LAMBDA_INV_M / mp.mpf(scale_m))))
        p_thresholds[label] = p_req

    results = {
        "fourier_control": fourier_ctrl,
        "p2_anchors": {
            "L_deg_ae_au": float(l_p2_ae_au),
            "L_deg_fan23_au": float(l_p2_fan_au),
            "L_deg_amu_au": float(l_p2_amu_au),
            "m_g_ae_ev": float(m_g_p2_ae_ev),
            "repulsive_zero_crossing_u": u_zero,
            "repulsive_zero_crossing_r_over_L": r_zero_over_l,
            "repulsive_zero_crossing_au": r_zero_au,
        },
        "solar_system_perihelion": solar_results,
        "wide_binary_profile": wide_binary_profile,
        "min_l_deg_wide_binary_20pct_au": min_l_wide_binary_au,
        "binary_pulsars": pulsar_summary,
        "lvk_gw_propagation": {
            "mg_over_lvk_gwtc3_bound": mg_ratio_lvk,
            "xi_40mpc_100hz": xi_40mpc,
            "xi_500mpc_100hz": xi_500mpc,
        },
        "vainshtein_collapse_p2": vainshtein_p2,
        "general_p_scaling": p_table,
        "p_min_thresholds_ae": p_thresholds,
        "verdict": "SUPER-UNITARY p=2 (736.4 AU) IS DECISIVELY KILLED (AND p=3..4 KILLED BY MW/CLUSTERS/LVK); SURVIVING SUPER-UNITARY SPACE COLLAPSES TO EXTREME p >= 7..15 (OR p -> inf GLOBAL k=0 SEQUESTERING)",
    }

    (out_dir / "wave4_p2_fakeon_results.json").write_text(json.dumps(results, indent=2) + "\n")

    # Concise stdout summary
    print(f"FOURIER_CONTROL_PASS={fourier_ctrl['all_passed']} (max_err={fourier_ctrl['max_fourier_abs_err']:.3e})")
    print(f"L_deg(p=2, a_e) = {float(l_p2_ae_au):.2f} AU | Fan23 = {float(l_p2_fan_au):.2f} AU | a_mu = {float(l_p2_amu_au):.2f} AU | m_g = {float(m_g_p2_ae_ev):.3e} eV")
    print(f"Repulsive force zero-crossing: r_0 = {r_zero_over_l:.4f} L_deg = {r_zero_au:.1f} AU")
    print("--- Solar System Perihelion Precession (p=2, a_e) ---")
    for r in solar_results:
        print(f"  {r['planet']:8s} (a={r['a_au']:6.2f} AU): dF/F={r['frac_force_dev_at_a']:.3e}, d_omega={r['dot_omega_exact_mas_cy']:10.3f} mas/cy vs {r['bound_mas_cy']:6.2f} -> {r['violation_factor']:8.1f}x (needs L>{r['min_l_deg_au_required']:.0f} AU)")
    print(f"--- Vainshtein at p=2 (L=736.4 AU) ---")
    print(f"  Sun: r_V(q=3)={vainshtein_p2['sun_rV_q3_au']:.3f} AU, r_V(q=5)={vainshtein_p2['sun_rV_q5_dhk_au']:.2f} AU, max={vainshtein_p2['sun_rV_universal_max_au']:.1f} AU")
    print(f"  MW:  r_V(q=3)={vainshtein_p2['mw_rV_q3_pc']:.4f} pc, r_V(q=5)={vainshtein_p2['mw_rV_q5_dhk_pc']:.4f} pc, max={vainshtein_p2['mw_rV_universal_max_pc']:.4f} pc << 8,200 pc")
    print(f"--- LVK GWs (100 Hz) ---")
    print(f"  m_g(p=2)/m_g(GWTC-3) = {mg_ratio_lvk:.1f}x | xi(40 Mpc)={xi_40mpc:.2f} | xi(500 Mpc)={xi_500mpc:.1f}")
    print("--- Minimum p Thresholds (a_e floor) ---")
    for k, v in p_thresholds.items():
        print(f"  {k:34s}: p_min = {v:.2f}")


if __name__ == "__main__":
    main()
