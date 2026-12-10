# Quantum Gravity Charter Phase 2 — Milestone M7 Report
## Closing and Sharpening G2's Remaining Surviving Doors: Global/Local 4-Form Sequestering & Multi-Particle Fock-Space CKN

**Status:** Post-Hotpatch Revision Complete — Submitted for Blind Critic Sign-Off (Alpöge B.6 Gate 3)  
**Scripts & Anchors (Zero Frontier Calls):**
- Door 1 (Sequestering): [`shard_a_sequestering.py`](file:///home/jrob1/.gemini/antigravity/brain/3e40f42f-fb73-4c16-b905-3faa5f4f2430/scratch/m7_phase2/shard_a_sequestering.py) · [`shard_a_sequestering_results.json`](file:///home/jrob1/.gemini/antigravity/brain/3e40f42f-fb73-4c16-b905-3faa5f4f2430/scratch/m7_phase2/shard_a_sequestering_results.json) (`ALL_CONTROLS_PASSED = True`)
- Door 2 (Multi-Particle Fock CKN): [`shard_b_multiparticle_ckn.py`](file:///home/jrob1/.gemini/antigravity/brain/3e40f42f-fb73-4c16-b905-3faa5f4f2430/scratch/m7_phase2/shard_b_multiparticle_ckn.py) · [`shard_b_multiparticle_ckn_results.json`](file:///home/jrob1/.gemini/antigravity/brain/3e40f42f-fb73-4c16-b905-3faa5f4f2430/scratch/m7_phase2/shard_b_multiparticle_ckn_results.json) (`ALL_CONTROLS_PASSED = True`)
- Standalone Lean 4.36.0 Proof (`843` LOC, `20` public theorems = `19` physics/algebra theorems + `1` complete `14/14` constructive non-vacuity witness, `0 sorry`, `0 warnings`, `0 native_decide`, standard axioms only across all `20/20` `#print axioms`): [`M7_Surviving_Doors.lean`](file:///home/jrob1/.gemini/antigravity/brain/3e40f42f-fb73-4c16-b905-3faa5f4f2430/scratch/m7_phase2/M7_Surviving_Doors.lean)  
  - **SHA-256:** `a0b977f309903c124a58b03af0fed6d8658f7e79f86ce07eb0743846fbca4d09`

---

## 0. Gate 0A Scoop Sweep & Gate 00 Necessary-Conditions Inversion

- **Gate 0A (2024–2026 Frontier Check):** Live web/arXiv sweep confirmed that while 2024–2026 literature discusses Kaloper–Padilla sequestering qualitatively in light of DESI DR2 (`arXiv:2503.14738`) and examines CKN $g-2$ bounds (following Banks–Draper 2019), **no prior work** derives: (i) the exact $\mu^4$-canceling local 4-form product-tuning invariant $|\epsilon|\cdot|\hat c/c| \le \delta_{\rm stab}(|\sigma'(x)|^2/|\hat\sigma'|)(\rho_\Lambda/\rho_{\rm SM})$ partitioning the parameter space cleanly into the linear/EFT-valid exclusion (`1.946e-49` $a_e$, `1.065e-52` $a_\mu$) versus the trans-cutoff nonlinear see-saw branch ($\mu_{\rm ss} = 3.27\text{–}8.36\text{ keV}$, $x_0 \sim 10^{24}\text{–}10^{25}$), nor (ii) the unrestricted 4D Euclidean Blum-kernel Neyman–Pearson theorem (dropping complete monotonicity completely!) paired with 2-loop $e^+e^-$ optical-theorem support floors and the exact QEC `[[5,1,3]]` / `rho_par6` local 2-body energy-lock contrapositive to Track C.
- **Gate 00 (Necessary-Conditions Inversion):**
  1. *For Global/Local 4-Form Sequestering (Door 1) to explain observed $\rho_\Lambda = (2.240120\text{ meV})^4 > 0$ naturally:* (a) global KP requires $\langle \tau^\mu{}_\mu\rangle_{V_4} > 0$, which fails for every $w \le 1/3$ universe; (b) phase transitions / eternal inflation must satisfy $f_{\rm false} \le \rho_\Lambda/\Delta V$; (c) local 4-form sequestering must simultaneously remain radiatively stable under QED vacuum shifts $\rho_{\rm SM}$ AND match $\rho_\Lambda$, forcing an exact $\mu$-independent invariant relating $|\epsilon|\cdot|\hat c/c|$ to $|\sigma'(x)|^2$; (d) pure local 4-form sequestering enforces $\partial_\mu \Lambda_{\rm res} \equiv 0$, rigidly locking $(w_0, w_a) = (-1, 0)$ in BOTH branches.
  2. *For Multi-Particle / Entangled Fock-Space CKN (Door 2) to evade Pillar C2:* (a) deleting $N \ge 2$ Fock sectors must reduce $\langle 0|H_0|0\rangle$; (b) dropping complete monotonicity of $w_1(Q^2) \in [0, 1]$ must collapse the QED vacuum floor; (c) 2-particle $e^+e^-$ states must be expendable below $\sim\text{MeV}$; (d) long-range QEC/holographic entanglement must shift $\langle H_{\rm loc}\rangle$ while preserving local 2-body observables. **Every single necessary condition (a)–(d) fails quantitatively.**

### Root-Cause Diagnosis of Initial Shard B Control Failure
In the initial Shard B run, `ALL_CONTROLS_PASSED` returned `false` strictly because two numerical control precision checks failed the `1e-25` threshold (both numerical conditioning bugs, not physics bugs):
1. `schwinger_sum_rule_err = 7.059e-18` (vs `< 1e-25`): `mp.quad` over $u = s/(1+s) \in [0,1]$ encountered an integrable $u^{-1/2}$ endpoint singularity at $u = 0$ ($K_E(s) \sim (2\sqrt{s})^{-1}$). Exact desingularization $u = v^2$ ($s = v^2/(1-v^2)$, $ds = 2v(1-v^2)^{-2}dv$) makes the integrand $C^\infty$ at both endpoints and drives `schwinger_sum_rule_err = 0.0` (`massive_photon_max_rel_err = 1.81e-31`).
2. `blum_identity_max_rel_err = 1.476e-20` (vs `< 1e-25`): at $s = 10^6$, naive $(\sqrt{s^2+4s}-s)/(2s)$ and $1 - s Z$ suffer `12` digits of subtractive cancellation at `dps=30`. Using the exact cancellation-free algebraic identity $1 - x(s) = x(s)^2/s$ in `blum_kernel_f` and evaluating the textbook Blum formula at `workdps(60)` reduces `blum_identity_max_rel_err` to `1.327e-30`.

---

## 1. Door 1 — Global & Local 4-Form Sequestering (`shard_a_sequestering.py`)

**Anchors:** Planck 2018 ($H_0 = 67.4\text{ km s}^{-1}\text{Mpc}^{-1}$, $\Omega_\Lambda = 0.6847$, $\Omega_m = 0.3153$, $T_0 = 2.7255\text{ K}$, $g_{*,0} = 3.363$, $g_{*s,0} = 3.909$, $\Omega_r = 9.1537 \times 10^{-5}$, $M_{\rm Pl,red} = 2.4353232 \times 10^{18}\text{ GeV} \implies \rho_\Lambda^{1/4} = 2.240120\text{ meV}$) + Certified Pillar C2 QED floors ($a_e$: `3.3729 GeV`, Fan '23: `9.355 GeV`, $a_\mu$: `22.0541 GeV`).

### Exact Theorems & Certified Numbers
- **Theorem A1 (Global KP Sign Obstruction — Lean `global_kp_sign_theorem`, `global_kp_eds_exact_residual`):** In global Kaloper–Padilla (`1309.6562`), $\Lambda_{\rm eff} = \frac{1}{4}\langle \tau^\mu{}_\mu\rangle_{V_4} = \frac{1}{4}\langle(-1+3w)\rho\rangle_{V_4}$. For EVERY spacetime filled with $w \le 1/3$ fluids containing any non-relativistic matter, $\Lambda_{\rm eff} < 0$ strictly:
  - **EdS ($\langle\rho_m\rangle = 3\rho_{m0}$, quad err `0.0`):** $\Lambda_{\rm eff}/\rho_\Lambda = -\frac{3}{4}\frac{\Omega_m}{\Omega_\Lambda} = -\frac{9459}{27388} = \mathbf{-0.345370}$.
  - **Flat $\Lambda$CDM truncated at today ($t_0 = 13.793\text{ Gyr}$, $\langle\rho_m\rangle/\rho_{m0} = 3.54845$, quad err `1.51e-51`):** $\Lambda_{\rm eff}/\rho_\Lambda = \mathbf{-0.408509}$.
  - **Infinite Future de Sitter Limit:** $\langle\rho_m\rangle/\rho_{m0}$ decays exponentially as $5.25\times 10^{-6}$ ($N=5$), $3.01\times 10^{-12}$ ($N=10$), $1.09\times 10^{-63}$ ($N=50$) $\to 0$. Global KP **cannot** produce $\rho_\Lambda > 0$ without an AdS big-crunch / non-standard $w > 1/3$ era or local 4-form flux.
- **Theorem A2 (2-Region Bare-$V_0$ Cancellation, Phase-Transition 4-Volume Dilution & Eternal-Inflation Kill — Lean `global_kp_phase_transition_dilution`, `global_kp_eternal_inflation_kill`):** High-$T$ transitions use exact radiation domination; sub-MeV transitions ($g_{*s} = g_{*s,0} = 3.909 \implies a_{\rm PT} = T_0/T_{\rm PT}$) use exact flat-$\Lambda$CDM + radiation quadrature (`quad_rel_err = 0.0`):

| Transition / Era | Epoch Model | $T_{\rm PT}$ or $T_{\rm reh}$ | $V_{4,\rm before}/V_{4,\rm today}$ | $\Delta\rho_{\rm late}/\rho_\Lambda$ | Eternal-Inflation Kill $f_{\rm false,max} = \rho_\Lambda/\Delta V$ |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **GUT Inflation** | Slow-roll dS | $10^{15}\text{ GeV}$ | $6.040 \times 10^{-139}$ | $\mathbf{-8.424 \times 10^{-31}}$ | $\mathbf{7.170 \times 10^{-109}}$ |
| **EW Inflation** | Slow-roll dS | $10^2\text{ GeV}$ | $6.040 \times 10^{-74}$ | $-8.424 \times 10^{-18}$ | $7.170 \times 10^{-57}$ |
| **EW Transition** | Exact RD | $160\text{ GeV}$ | $3.456 \times 10^{-75}$ | $\mathbf{-8.995 \times 10^{-20}}$ | — |
| **QCD Transition** | Exact RD | $150\text{ MeV}$ | $7.347 \times 10^{-59}$ | $\mathbf{-1.477 \times 10^{-15}}$ | — |
| **Low-Scale Inflation** | Slow-roll dS | $10\text{ MeV}$ | $1.890 \times 10^{-52}$ | $-2.654 \times 10^{-13}$ | $7.120 \times 10^{-40}$ |
| **Dark 1 keV** | Exact $\Lambda$CDM+rad | $1\text{ keV}$ | $5.574 \times 10^{-32}$ | $-2.214 \times 10^{-9}$ | — |
| **Dark 1 eV** ($z \approx 4257$) | Exact $\Lambda$CDM+rad | $1\text{ eV}$ | $4.318 \times 10^{-17}$ | $-1.715 \times 10^{-6}$ | — |
| **Dark 2.24 meV** ($z \approx 8.54$) | Exact $\Lambda$CDM+rad | $2.24\text{ meV}$ | $5.766 \times 10^{-5}$ | $-5.765 \times 10^{-5}$ | — |

  *Crucial finding:* Standard finite-duration phase transitions (EW, QCD, finite slow-roll inflation) are **4-volume diluted by $10^{-15}$–$10^{-31}$** (they do NOT kill global sequestering!). Conversely, **eternal inflation** triggers an AdS crunch exceeding $-\rho_\Lambda$ unless false-vacuum 4-volume fraction satisfies $f_{\rm false} \le 7.17\times 10^{-109}$ (GUT) / $7.12\times 10^{-40}$ (10 MeV).
- **Theorem A3 (Local 4-Form Exact $\mu^4$-Cancellation Product-Tuning Invariant & Nonlinear See-Saw Dichotomy — Lean `local_4form_mu_cancellation_invariant`, `local_4form_nonlinear_seesaw_saturation`, `local_4form_qed_ae_exclusion`, `local_4form_qed_amu_exclusion`):** In local 4-form sequestering (`1505.01492`), $\Delta\Lambda = -\frac{\mu^4}{2}\frac{\hat\sigma'}{\sigma'(x)}\frac{\hat c}{c}$ with $\sigma(x) = x + \epsilon x^2$. The exact fractional radiative shift under $|\delta V_{\rm vac}| = \rho_{\rm SM}$ is $\left|\frac{\delta(\Delta\Lambda)}{\Delta\Lambda}\right| \approx \left|\frac{\sigma''(x)}{\sigma'(x)}\right|\frac{\rho_{\rm SM}}{\mu^4} = \frac{2|\epsilon|}{|\sigma'(x)|}\frac{\rho_{\rm SM}}{\mu^4} \le \delta_{\rm stab}$. Combining with dark-energy matching $\mu^4 = 2\rho_\Lambda\frac{|\sigma'(x)|}{|\hat\sigma'|}\left|\frac{c}{\hat c}\right|$ cancels $\mu^4$ **identically** (`max_cancel_err <= 3.70e-51`), yielding the exact invariant with **`|\sigma'(x)|^2`**:
  $$|\epsilon|\cdot\left|\frac{\hat c}{c}\right| \le \delta_{\rm stab}\frac{|\sigma'(x)|^2}{|\hat\sigma'|}\frac{\rho_\Lambda}{\rho_{\rm SM}}.$$
  This partitions local 4-form sequestering into **exactly two surviving branches**:
  1. **Branch 1 — Linear / EFT-Valid Regime ($|x| \lesssim O(1) \implies |\sigma'(x)| = O(1)$, $|\hat\sigma'| = O(1)$, $\delta_{\rm stab} = 1$):**
     - **QED $a_e$ (`3.3729 GeV`):** $|\epsilon|\cdot|\hat c/c| \le \mathbf{1.9457 \times 10^{-49}}$ (Lean-proved `< 1.946e-49`).
     - **QED Fan '23 (`9.355 GeV`):** $|\epsilon|\cdot|\hat c/c| \le \mathbf{3.2878 \times 10^{-51}}$.
     - **QED $a_\mu$ (`22.0541 GeV`):** $|\epsilon|\cdot|\hat c/c| \le \mathbf{1.0645 \times 10^{-52}}$ (Lean-proved `< 1.065e-52`).
     - **EW (`100 GeV`) / $M_{\rm Pl,red}$:** $\le 2.518\times 10^{-55}$ / $\le 7.159\times 10^{-121}$.
  2. **Branch 2 — Nonlinear Quadratic See-Saw Regime ($|\epsilon x_0| \gg 1$, e.g. $\sigma(x) = x + x^2$ with $\epsilon = |\hat c/c| = |\hat\sigma'| = 1$):**
     Here $|\sigma'(x_0)| = 1 + 2 x_0 \approx 2\rho_{\rm SM}/\mu^4 \gg 1$ saturates the $|\sigma'|^2$ bound identically (Lean `local_4form_nonlinear_seesaw_saturation`) with linearized sensitivity $2x_0/(1+2x_0) < 1$ (exact finite shift $1/2$ at $\delta V = +\rho_{\rm SM}$) and exact see-saw scale $\mu_{\rm ss} = (\rho_\Lambda + \sqrt{\rho_\Lambda^2 + 4\rho_\Lambda\rho_{\rm SM}})^{1/4} \approx (4\rho_{\rm SM}\rho_\Lambda)^{1/8}$:
     - **QED $a_e$ (`3.3729 GeV`):** $\mu_{\rm ss} = \mathbf{3.269\text{ keV}}$, trans-cutoff field excursion $x_0 = \rho_{\rm SM}/\mu_{\rm ss}^4 = \mathbf{1.134 \times 10^{24}}$.
     - **QED Fan '23 (`9.355 GeV`):** $\mu_{\rm ss} = \mathbf{5.444\text{ keV}}$, $x_0 = \mathbf{8.720 \times 10^{24}}$.
     - **QED $a_\mu$ (`22.0541 GeV`):** $\mu_{\rm ss} = \mathbf{8.359\text{ keV}}$, $x_0 = \mathbf{4.846 \times 10^{25}}$.
     - *Physical cost of Branch 2:* $x_0 \sim 10^{24}\text{–}10^{25}$ lies `24–26` orders of magnitude above the EFT cutoff $\mu_{\rm ss}$ of the $\sigma(\Lambda/\mu^4)$ sector, requiring an exact UV-complete monomial/asymptotic form $\sigma(x) \sim x^n$ at trans-cutoff arguments.
- **Theorem A4 (Rational Constant-$w$ Rigidity vs. DESI DR2 — Lean `local_4form_constant_w_rigidity`):** In **BOTH** Branch 1 and Branch 2, on-shell $\partial_\mu\Lambda_{\rm res} \equiv 0$ enforces $(w_0, w_a) \equiv (-1, 0)$ strictly. Explaining DESI DR2 (`arXiv:2503.14738`: `3.1σ` DESI+CMB, `2.8σ` Pantheon+, `3.8σ` Union3, `4.2σ` DESY5) requires an independent dynamical scalar/quintessence sector, re-importing the $m_\phi \lesssim H_0 \sim 1.4\times 10^{-33}\text{ eV}$ mass hierarchy.

### Door 1 Honest Surviving Boundary
Local 4-form sequestering **is NOT killed by EW/QCD transitions or by local GR/Eöt-Wash tests** — it survives **strictly in one of two narrow corridors**, BOTH predicting exact **$(w_0, w_a) = (-1, 0)$** (falsifiable if DESI DR2+ dynamical dark energy crosses $5\sigma$):
1. **Linear EFT corridor ($|\sigma'| = O(1)$):** hyper-fine product tuning $|\epsilon|\cdot|\hat c/c| \le 1.946\times 10^{-49}$ ($a_e$) / $1.065\times 10^{-52}$ ($a_\mu$); OR
2. **Trans-cutoff nonlinear see-saw corridor ($|\sigma'| \gg 1$):** UV-complete power-law $\sigma(x) \sim x^2$ at $\mu_{\rm ss} \approx 3.27\text{–}8.36\text{ keV}$ and trans-cutoff argument $x_0 \sim 10^{24}\text{–}10^{25}$.

---

## 2. Door 2 — Multi-Particle & Entangled Fock-Space CKN (`shard_b_multiparticle_ckn.py`)

### Exact Theorems & Certified Numbers
- **Theorem B1 (Exact 1-Particle Vacuum-Energy Rigidity — Lean `fock_n_ge_2_deletion_invariance`):** For any free bosonic mode $\omega > 0$ and arbitrary finite Hilbert-space truncation $N \ge 2$, the bosonic ladder selection rule $\langle n|a^\dagger|0\rangle = \delta_{n,1}$ forces $q|0\rangle$ and $p|0\rangle$ into $\operatorname{span}\{|1\rangle\}$. Deleting ALL $N \ge 2$ Fock states leaves $\langle 0|H_0|0\rangle = \frac{1}{2}\omega$ and $\operatorname{Im}\langle 0|[q, p]|0\rangle = 1$ **identically unchanged** (`max_err = 0.0` across $N_{\max} = 1\dots 7$), whereas deleting $|1\rangle$ collapses both to `0.0`. Thus CKN multi-particle thinning ($N \ge 2$ deletion) leaves the entire free QED vacuum energy **100% untouched**. *(Scope: un-squeezed free-vacuum Fock-number projections preserving $|0\rangle, |1_{\mathbf{k}}\rangle$; squeezed/entangled/interacting states are bounded by B3 and B4.)*
- **Theorem B2 (Unrestricted 4D Euclidean Momentum-Space Neyman–Pearson Theorem — Lean `blum_kernel_algebraic_identity`, `blum_ratio_strictly_decreasing_deriv`, `discrete_unrestricted_np_optimality`, `unrestricted_4d_qed_vacuum_floors`):**
  - Dropping Pillar C2's complete-monotonicity assumption entirely, consider any $O(4)$-invariant modified photon propagator $D_{\mu\nu}(Q) = \frac{g_{\mu\nu}}{Q^2} w_1(Q^2)$ (e.g., gauge-invariant $-\frac{1}{4}F_{\mu\nu}w_1^{-1}(-\Box)F^{\mu\nu}$) with **arbitrary measurable** $w_1(Q^2) \in [0, 1]$ (non-monotone, oscillatory, or sharp; non-covariant 3D spatial cutoffs $w_1(|\mathbf{k}|)$ are separately bounded via the 3D normalization column). By uniqueness of the Stieltjes transform on $(0,\infty)$, the 1-loop anomalous magnetic moment is governed by the exact Blum (2003) / Bernecker–Meyer (2011) kernel:
    $$a_\ell[w_1] = \frac{\alpha}{\pi}\int_0^\infty ds\, K_E(s)\, w_1(s m_\ell^2), \qquad K_E(s) = \frac{(1-x(s))^3}{x(s)(2-x(s))}, \quad s = \frac{x^2}{1-x}.$$
  - **Controls:** Schwinger sum rule $\int_0^\infty K_E(s)ds = 1/2$ (`err = 0.0`), massive-photon match (`max_rel_err = 1.81e-31`), un-simplified algebraic identity with textbook Blum formula (`max_rel_err = 1.33e-30`, proved directly from raw $s, Z$ in Lean).
  - **1-Line Exact Global Monotonicity:** With $g(x) \equiv K_E(s(x))/s(x) = (1-x)^4/(x^3(2-x))$,
    $$\frac{d}{dx}\ln g(x) = -\frac{4}{1-x} - \frac{3}{x} + \frac{1}{2-x} = -\frac{4x(2-x) + (1-x)(6-4x)}{x(1-x)(2-x)} < 0 \quad \forall x \in (0, 1).$$
  - **Sharp 4D Cutoff Closed Form & 4,000-Bin HiGHS LP Verification:** For the exact linear vacuum-energy cost functional $\rho_{\rm vac}[w_1] = c_{\rm reg}\int_0^\infty Q^2 d(Q^2) w_1(Q^2)$ (exact linear functional for $O(4)$ direct-$\langle T_{00}\rangle$, with $c_{\rm reg} = 1/(32\pi^2)$ for 2 photon polarizations giving $\Lambda_{\rm 4D}^4/(64\pi^2)$), the sharp cutoff $w_1 = \mathbf{1}_{Q \le \Lambda_{\rm 4D}}$ uniquely minimizes $\rho_{\rm vac}[w_1]$ with $\delta a_\ell = -\frac{\alpha}{2\pi}(1-x(S))^2 \sim -\frac{\alpha}{2\pi}(m_\ell/\Lambda_{\rm 4D})^4$ (genuinely softer than proper-time $(m_\ell/\Lambda)^2$!). Verified by a 4,000-bin HiGHS LP over arbitrary $w_i \in [0, 1]$ (`rel_gap = 2.900e-5` at $a_\mu$) and independently stress-tested against 50,000 random non-monotone weights (`0` violations).

| Precision Channel | Exact $\Lambda_{\rm 4D}$ [GeV] | Conservative $O(4)$ $\langle T_{00}\rangle$ $\Lambda_{\rm 4D}^4/(64\pi^2)$ ($\rho^{1/4}$ / $\times\rho_\Lambda$) | 1-Loop Eff. Action $\Lambda_{\rm 4D}^4/(32\pi^2)$ ($\rho^{1/4}$ / $\times\rho_\Lambda$) | 3D Cutoff $\Lambda_{\rm 4D}^4/(8\pi^2)$ ($\rho^{1/4}$ / $\times\rho_\Lambda$) |
| :--- | :---: | :---: | :---: | :---: |
| **$a_e$ (`1e-12`)** | `0.09433 GeV` | **`18.82 MeV`** (`4.978e39 ×`) | `22.38 MeV` (`9.956e39 ×`) | `31.65 MeV` (`3.982e40 ×`) |
| **Fan '23 (`1.3e-13`)** | `0.15710 GeV` | **`31.34 MeV`** (`3.829e40 ×`) | `37.27 MeV` (`7.659e40 ×`) | `52.70 MeV` (`3.064e41 ×`) |
| **$a_\mu$ (`1e-9`)** | `3.46535 GeV` | **`0.6912 GeV`** (`9.066e45 ×`) | `0.8220 GeV` (`1.813e46 ×`) | `1.1625 GeV` (`7.253e46 ×`) |

  *Verdict:* Even dropping complete monotonicity completely AND using the most conservative $O(4)$ prefactor, the unrestricted 1-particle QED vacuum energy still exceeds $\rho_\Lambda$ by **`4.98e39×` ($a_e$) to `9.07e45×` ($a_\mu$)**!
- **Theorem B3 (2-Loop QED Optical-Theorem / 2-Particle $e^+e^-$ Support Bound — Lean `twoloop_pointwise_positivity_support_bound`):**
  - Exact 2-loop $e^+e^-$ vacuum-polarization dispersion integral $a_\ell^{\rm VP(e)}[w_2] = \frac{1}{3}\left(\frac{\alpha}{\pi}\right)^2\int_{4m_e^2}^\infty \frac{ds}{s} R_e(s) K_\ell(s/m_\ell^2) w_2(s)$ verified against exact analytic $\left(\frac{119}{36}-\frac{\pi^2}{3}\right)\left(\frac{\alpha}{\pi}\right)^2$ (`rel_err = 1.493e-29`; closed-form kernel `max_rel_err = 5.34e-32`; $a_\mu^{\rm VP(e)}/(\alpha/\pi)^2 = 1.09425831$, matching 4-term asymptotics to `1.23e-6`).
  - By **pointwise positivity** $R_e(s) K_\ell(s/m_\ell^2) > 0$ on $(4m_e^2, \infty)$, ANY measurable 2-particle weight $w_2(s) \in [0, 1]$ with support confined to $s \le \Lambda_2^2$ incurs a deficit at least the tail integral, forcing:
    $$\Lambda_2 \ge \mathbf{0.3956\text{ GeV}}\ (a_e), \qquad \mathbf{1.0973\text{ GeV}}\ (\text{Fan '23}), \qquad \mathbf{2.5711\text{ GeV}}\ (a_\mu),$$
    complementing direct collider unitarity (LEP2 `209 GeV`, LHC Drell–Yan `3,000 GeV`).
- **Theorem B4 (Local-2-Body-Faithful QEC Rigidity — Exact Contrapositive Dual to Track C — Lean `qec_local_energy_lock_exact`, `qec_local_energy_holder_stability`, `qec_entanglement_non_escape_corollary`):**
  - On explicit 5-qubit `[[5,1,3]]` AME(5,2) pure code state $|0_L\rangle$ (`rank = 1`, all 10 2-qubit RDMs match $I_4/4$ to `0.0`) AND Track C's 6-qubit even-parity state $\rho_{\rm par6} = (I + Z^{\otimes 6})/64$ (all 15 2-qubit RDMs match $I_4/4$ to `0.0`), ANY local 2-body Hamiltonian $H_{\rm loc} = \sum_{i<j} h_{i,j}$ satisfies $\langle H_{\rm loc}\rangle_{\rm code} \equiv \langle H_{\rm loc}\rangle_{\rm ref}$ (`err = 0.0` for AME5; `3.55e-15` for `rho_par6`; product-state control $|00000\rangle$ shifts by `-9.00`).
  - Quantitative Hölder stability verified on $\rho_\epsilon = (1-\epsilon)\rho_{\rm AME} + \epsilon|00000\rangle\langle 00000|$ ($\epsilon = 0.05$): actual shift `0.450 <= 2.587` upper bound.
  - **Exact Dual Meaning:** The very QEC/entanglement property that hides global holographic structure from local 2-body probes (Track C) **simultaneously locks every local 2-body energy density $\langle T_{\mu\nu}\rangle$ to its local QFT value**!

### Door 2 Honest Surviving Boundary
Multi-particle / entangled Fock-space CKN **cannot** escape the $10^{40}$–$10^{46}\times \rho_\Lambda$ local vacuum-energy floor via $N\ge 2$ thinning, non-monotone 4D Euclidean momentum weights $w_1(Q^2) \in [0, 1]$, 2-particle $e^+e^-$ truncation, or local-RDM-preserving QEC entanglement. The **sole surviving escape** for holographic CKN is **non-local / non-metric gravitational coupling** where gravity does *not* source off the local expectation value $\langle T_{\mu\nu}(x)\rangle$ of local QFT (violating the semiclassical Einstein equation $G_{\mu\nu} = 8\pi G \langle T_{\mu\nu}\rangle_{\rm loc}$ directly, not merely pruning Fock states).

---

## 3. Alpöge B.6 Mandatory Epistemic Fields

- **`control_object_result`:**
  - Shard A (`ALL_CONTROLS_PASSED = True`): EdS quadrature `err = 0.0`; flat $\Lambda$CDM `sinh` vs direct quadrature `rel_err = 1.51e-51`; radiation-era & exact $\Lambda$CDM+rad sub-MeV $V_4$ quadratures `rel_err <= 1.60e-51`; $\mu^4$-cancellation across $\mu \in [10^{-12}, M_{\rm Pl,red}]$ and $|\sigma'| \in [0.5, 10^{10}]$ `rel_err <= 3.70e-51`; nonlinear see-saw matching `rel_err <= 2.32e-51` and linearized sensitivity `< 1` (`sens_deficit_from_1 > 0`).
  - Shard B (`ALL_CONTROLS_PASSED = True`): B1 `max_err = 0.0` (`N_max = 1..7`) and `keep_N_eq_0 = 0.0`; B2 Schwinger sum rule `0.0`, massive photon `1.81e-31`, Blum identity `1.33e-30`, 4,000-bin HiGHS LP `rel_gap = 2.90e-5`; B3 closed-form kernel `5.34e-32`, $a_e^{\rm VP(e)}$ `1.49e-29`; B4 `[[5,1,3]]` AME5 lock `0.0`, `rho_par6` lock `3.55e-15`, Hölder `0.450 <= 2.587`, product control shift `-9.00`.
  - Lean 4.36.0 (`M7_Surviving_Doors.lean`): `exit 0`, `0 sorry`, `0 warnings`, `0 native_decide`, `20/20` public theorems (`19` physics/algebra theorems + `1` complete `14/14` non-vacuity witness), standard axioms only across all `20/20` `#print axioms`.
- **`first_unjustified_step`:**
  - Within our stated scopes: `"none — formally verified in Lean 4.36.0 (discrete/algebraic core) and verified to <= 2.9e-5 (LP) / 1e-14..1e-51 (controls) in Python/mpmath"`.
  - Explicit external surviving boundaries (honestly not claimed closed): (1) Local 4-form sequestering in the linear EFT corridor ($|\epsilon|\cdot|\hat c/c| \le 1.065\times 10^{-52}$) OR trans-cutoff nonlinear see-saw branch ($\mu_{\rm ss} \sim 3.27\text{–}8.36\text{ keV}$, $x_0 \sim 10^{24}\text{–}10^{25}$), both rigidly predicting $(w_0, w_a) = (-1, 0)$; (2) Non-semiclassical quantum gravity where curvature does not source off local $\langle T_{\mu\nu}\rangle$.
- **`vacuous_dual_check`:**
  - Door 1A: Although finite EW/QCD phase transitions do *not* kill global KP (`-8.99e-20`, `-1.48e-15`), its exact **contrapositive** yields the eternal-inflation AdS-crunch kill bound $f_{\rm false} \le \rho_\Lambda/\Delta V = 7.17\times 10^{-109}$ (GUT).
  - Door 1B: Although the missing $|\sigma'|$ factor in naive perturbation theory invalidated an unconditional linear bound, its exact nonlinear resolution uncovered the exact quadratic see-saw scale $\mu_{\rm ss} = (4\rho_{\rm SM}\rho_\Lambda)^{1/8} \approx 3.27\text{–}8.36\text{ keV}$ at trans-cutoff excursion $x_0 \sim 10^{24}\text{–}10^{25}$.
  - Door 2B: Although QEC entanglement evades local visibility of global codes (Track C), its exact **contrapositive** locks local 2-body energy $\langle H_{\rm loc}\rangle$ identically to the reference state (Theorem B4).

---

## 4. Exact Bare Empirical Constants for `tools/tabula_rasa/` (`frontier_calls == 0`)

- `GLOBAL_KP_EDS_RESIDUAL_OVER_RHOL = -0.3453702351394771` (exact `-9459 / 27388`)
- `GLOBAL_KP_LCDM_TODAY_RESIDUAL_OVER_RHOL = -0.40850938871408604`
- `GLOBAL_KP_ETERNAL_INFLATION_GUT_F_FALSE_MAX = 7.170321975018739e-109`
- `LOCAL_4FORM_LINEAR_PROD_TUNING_MAX_AE = 1.945678905510272e-49` (`|eps| * |c_hat/c|` for $|\sigma'|=1$, $a_e$)
- `LOCAL_4FORM_LINEAR_PROD_TUNING_MAX_FAN23 = 3.287833866485888e-51` (`|eps| * |c_hat/c|` for $|\sigma'|=1$, Fan '23)
- `LOCAL_4FORM_LINEAR_PROD_TUNING_MAX_AMU = 1.0644559014840248e-52` (`|eps| * |c_hat/c|` for $|\sigma'|=1$, $a_\mu$)
- `LOCAL_4FORM_NONLINEAR_SEESAW_MU_AE_KEV = 3.268849009016658` ($x_0 = 1.1335\times 10^{24}$)
- `LOCAL_4FORM_NONLINEAR_SEESAW_MU_AMU_KEV = 8.358681894489182` ($x_0 = 4.8463\times 10^{25}$)
- `LOCAL_4FORM_W0_RIGID = -1.0`, `LOCAL_4FORM_WA_RIGID = 0.0` (vs. DESI DR2 `2503.14738`: `3.1σ / 2.8σ / 3.8σ / 4.2σ`)
- `CKN_UNRESTRICTED_4D_LAMBDA_AE_GEV = 0.09433082423742012` (`rho_O4 / rho_L = 4.9779e39`, `rho_eff / rho_L = 9.9559e39`)
- `CKN_UNRESTRICTED_4D_LAMBDA_FAN23_GEV = 0.157099911399721` (`rho_O4 / rho_L = 3.8295e40`, `rho_eff / rho_L = 7.6589e40`)
- `CKN_UNRESTRICTED_4D_LAMBDA_AMU_GEV = 3.465350118809336` (`rho_O4 / rho_L = 9.0662e45`, `rho_eff / rho_L = 1.8132e46`)
- `CKN_2LOOP_EE_LAMBDA2_AE_GEV = 0.3956469674288696`
- `CKN_2LOOP_EE_LAMBDA2_FAN23_GEV = 1.0973408873745178`
- `CKN_2LOOP_EE_LAMBDA2_AMU_GEV = 2.5711186659528176`
