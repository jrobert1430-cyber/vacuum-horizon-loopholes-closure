# Wave 4 Opening Probe — Super-Unitary $p = 2$ Lee–Wick / Fakeon Degravitation (`736.4 AU`)

**Script & JSON Receipt:** [`probe_p2_fakeon.py`](file:///home/jrob1/.gemini/antigravity/brain/3e40f42f-fb73-4c16-b905-3faa5f4f2430/scratch/wave4_probe/probe_p2_fakeon.py) · [`wave4_p2_fakeon_results.json`](file:///home/jrob1/.gemini/antigravity/brain/3e40f42f-fb73-4c16-b905-3faa5f4f2430/scratch/wave4_probe/wave4_p2_fakeon_results.json)  
**Control Verification:** Direct 3D Fourier transform vs. exact closed-form $V_2(r)/V_N(r) = e^{-u}\cos u$ ($u = r/(\sqrt{2} L_{\text{deg}})$) passes across all test radii with **`max_err = 1.874e-16`**; exact radial derivative & small-$x$ Taylor expansion verified to `< 1e-30` / `< 1e-14`.

---

## Executive Verdict: **DECISIVELY KILLED AT $p = 2$ (AND $p = 3, 4$)**

Despite super-unitary $p = 2$ Lee–Wick / fakeon degravitation ($\mathcal{F}_2(k_E^2) = k_E^4/(k_E^4 + m_g^4)$) canceling the $O((r/L)^2)$ Yukawa force deviation identically ($\operatorname{Re}(1+i)^2 = 0$), its exact static potential and force
$$\frac{V_2(r)}{V_N(r)} = e^{-u}\cos u,\qquad \frac{F_2(r)}{F_N(r)} = e^{-u}\big[\cos u + u(\cos u + \sin u)\big] = 1 - \frac{1}{3\sqrt{2}}\left(\frac{r}{L_{\text{deg}}}\right)^3 + O\!\left(\frac{r^4}{L_{\text{deg}}^4}\right)$$
($u \equiv r/(\sqrt{2} L_{\text{deg}})$) induce a leading repulsive Hookean/de Sitter-like radial perturbation $\delta a_r = +\frac{G M}{3\sqrt{2} L_{\text{deg}}^3} r$ and flip gravity **repulsive** above $r_0 = 3.0705\,L_{\text{deg}}$. At the weakest certified QED $a_e$ floor ($L_{\text{deg}} = \mathbf{736.38\text{ AU}}$, $m_g = 1.791\times 10^{-21}\text{ eV}$; shrinking to `265.50 AU` at Fan '23 and `112.62 AU` at $a_\mu$), $p = 2$ is decisively killed across four independent astrophysical regimes — even with nonlinear Vainshtein screening:

| Regime / Probe | Exact $p=2$ Prediction ($L_{\text{deg}} = 736.38\text{ AU}$) | Published Bound / Observation | Violation / Verdict |
| :--- | :--- | :--- | :--- |
| **Saturn Perihelion** (`9.58 AU`, **unscreened** even at $q=5$ $r_V = 5.66\text{ AU}$) | $\Delta\dot\omega = \mathbf{+3{,}367.2\text{ mas/cy}}$ ($\delta F/F = 5.16\times 10^{-7}$) | Cassini / Pitjeva `0.47 mas/cy` (conservative INPOP `2.0 mas/cy`) | **`7,164×`** (`1,684×` cons.) — requires $L_{\text{deg}} > 14{,}196\text{ AU}$ |
| **Mars / Earth / Mercury** (`1.52 / 1.00 / 0.39 AU`, linear) | `+214.6` / `+114.6` / `+27.0 mas/cy` | `0.04` / `0.20` / `3.00 mas/cy` | **`5,364×`** / **`573×`** / **`9.0×`** |
| **Uranus / Neptune** (`19.2 / 30.1 AU`, unscreened for $q \le 5$) | `+9,480` / `+18,415 mas/cy` | `50` / `100 mas/cy` | **`190×`** / **`184×`** |
| **Gaia DR3 Wide Binaries / Oort Cloud / Proxima Cen** | Gravity flips **REPULSIVE** at **$r_0 = 2{,}261.0\text{ AU}$** | Keplerian bound binaries to `10,000–30,000 AU` (`<20%` dev.) | **FATAL** — requires $L_{\text{deg}} > 10{,}560\text{ AU}$ |
| **Binary Pulsars** (Hulse–Taylor / Double Pulsar) | Static $\delta F/F \sim 10^{-15}$ (tiny); $E_{\text{GW}}/m_g \sim 165\text{–}523$; **NO $k^2=0$ pole** | Observed GR quadrupole orbital decay to `0.1%` | Static shift safe, **but** pure fakeon projection removes asymptotic on-shell gravitons completely |
| **LVK GWs** (`40–500 Mpc`, `100 Hz`) | $m_g = 1.791\times 10^{-21}\text{ eV}$; $\xi(40\text{ Mpc}) = 24.3$, $\xi(500\text{ Mpc}) = 303.3$ | GWTC-3 $m_g \le 1.27\times 10^{-23}\text{ eV}$ | **`141.0×`** mass violation / $e^{-24}$–$e^{-303}$ complex-pole damping |
| **Milky Way Disk** (`8.2 kpc`) + Universal Vainshtein | $r_V(\text{MW}) \le \max(r_s, L_{\text{deg}}) = \mathbf{0.0957\text{ pc}}$ ($q=3$: `0.0107 pc`, $q=5$: `0.0069 pc`) | Bound galactic disk out to `> 15 kpc` | **FATAL** — unscreened $85{,}000\times$ inside Solar circle |

---

## Asymptotic Collapse of the Super-Unitary $p \ge 2$ Escape Toward $p \to \infty$ ($k = 0$ Sequestering)

At the certified QED $a_e$ vacuum floor ($\ln(\rho_{\text{SM}}/\rho_\Lambda) = 112.161$), pushing $L_{\text{deg}}(p) = H_\Lambda^{-1}(\rho_\Lambda/\rho_{\text{SM}})^{1/(2p)}$ past astrophysical and cosmological scales forces extreme pole order:
- **Saturn / Gaia Wide Binaries (`~10–14 kAU`):** $p \ge 2.23$ (kills $p = 2$).
- **LVK GWTC-3 $m_g$ scale (`1.55e16 m`):** $p \ge 2.43$ (kills $p = 2$).
- **Milky Way Disk (`10 kpc`):** **$p \ge 4.25 \implies p \ge 5$** (kills $p = 2, 3, 4$, including G2's $p = 3$ `40.92 pc` benchmark!).
- **Galaxy Clusters (`1 Mpc`):** **$p \ge 6.53 \implies p \ge 7$**.
- **Cosmological BAO / Linear Growth (`100 Mpc`):** **$p \ge 14.07 \implies p \ge 15$**.

**Conclusion:** Super-unitary local fakeon/Lee–Wick degravitation at $p = 2, 3, 4$ is **already closed** by Solar System, Gaia wide-binary, Milky Way, and LVK data; surviving local super-unitary filters are pushed to extreme non-minimal pole orders $p \ge 7\text{–}15$, asymptotically collapsing into Loophole Class 1 (**strictly $k = 0$ global sequestering**, targeted in Phase 2 Milestone **M7**).
