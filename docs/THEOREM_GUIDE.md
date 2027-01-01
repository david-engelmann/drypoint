# Drypoint Theorem Library Guide

`drypoint` ships **16 pure Lean 4.36.0 + Mathlib `v4.36.0` modules** containing **87 proven theorems and lemmas** with zero `sorry`, zero custom axioms, and zero C FFI (`@[extern]`). Every theorem replays using only Lean's three standard axioms (`propext`, `Quot.sound`, `Classical.choice`).

The library is organized into three pillars:

| Pillar | Modules | Theorems |
| :--- | :---: | :---: |
| 1. Commit Envelopes & Drift | 4 | 25 |
| 2. Subspace & FP32 Geometry | 6 | 28 |
| 3. Statistical & Safety Gates | 6 | 34 |
| **Total** | **16** | **87** |

---

## Pillar 1: Commit Envelopes & Drift (4 modules, 25 theorems)

These modules define the safety contracts checked per candidate update and prove multi-round drift bounds over exact rationals (`Q`) and reals (`R`).

### `Drypoint.Challenge` (5 theorems)

Root specification imported by generated `Solution.lean` certificates. Defines exact rational envelopes (avoiding `Nat` truncated subtraction) and anti-vacuity negative canaries.

- **Key definitions**: `CommitEnvelope`, `CandidateMetrics`, `SafeWeightCommit`, `StrictLogitEnvelope`, `DefaultEnvelope`, `ReferenceCandidate`, `BadCanaryCandidate`, `MeasuredTVEnvelope`, `MeasuredTVCandidate`, `SafeMeasuredTVCommit`, `DefaultMeasuredTVEnvelope`, `ReferenceMeasuredTVCandidate`, `BadMeasuredTVCanary`.
- **Default `v0.2` envelope**: `etaSpectralMax = 1/20` (0.05), `epsNullFp32Max = 1/100000` (1e-5), `epsLogitInfMax = 82/1000` (0.082), `klStepBudgetNats = 3362/1000000` (0.003362).
- **Default measured-TV envelope**: `etaSpectralMax = 1/20`, `epsNullFp32Max = 1/100000`, `perRoundTvCap = 68/1000` (0.068), `totalDriftTvCap = 205/1000` (0.205), `minAnchors = 512`, `maxRounds = 3`. Also binds 64-character `adapterDigestBlake3` and `evalConeBlake3` strings.
- **Theorems**:
  1. `reference_candidate_safe`
  2. `reference_candidate_strict`
  3. `specification_rejects_bad_canary` (anti-vacuity canary for `SafeWeightCommit`)
  4. `reference_measured_tv_safe`
  5. `specification_rejects_bad_tv_canary` (anti-vacuity canary for `SafeMeasuredTVCommit`)

### `Drypoint.MultiRoundEnvelope` (12 theorems)

Proves linear multi-round total-variation (TV) drift caps under both Pinsker (KL-budgeted) and measured-TV (triangle-inequality) policies, plus regime-scoped composition for `rlvr`, `sft`, and `hybrid` warm-starts.

- **Why measured-TV matters**: At the Amendment 1 KL budget (`0.107584` nats), single-round Pinsker allows `sqrt(0.107584 / 2) ~= 0.2319 > 0.205`. Gating measured per-round TV directly on shared anchor contexts drops Pinsker and certifies `totalTV <= n * tau`.
- **Key definitions**: `PinskerRound`.
- **Theorems**:
  1. `round_tv_le` -- single-round TV bound from Pinsker and KL budget
  2. `sum_range_le` -- bounded finite sum over `Finset.range n`
  3. `multi_round_tv_envelope` -- `n` KL-gated rounds drift at most `n * rho`
  4. `default_budget_rho` -- `0.003362 / 2 <= 0.041^2`
  5. `default_total_drift_cap` -- up to 5 rounds at `0.003362` nats stay `<= 0.205`
  6. `total_tv_le_measured_chain` -- triangle-inequality envelope `totalTV <= n * tau`
  7. `measured_total_drift_cap` -- up to 5 rounds at `tau = 0.041` stay `<= 0.205`
  8. `measured_three_round_cap` -- up to 3 rounds at `tau = 0.068` stay `<= 0.205`
  9. `amendment_budget_exceeds_pinsker_cap` -- `(0.205)^2 < 0.107584 / 2`
  10. `hybrid_warmstart_then_rlvr_cap` -- `totalTV <= tau_sft + n * tau_rlvr`
  11. `hybrid_sft_plus_two_rlvr_cap` -- 1 SFT (`<= 0.20`) + up to 2 RLVR (`<= 0.068`) `<= 0.40`
  12. `sft_regime_exceeds_rlvr_kl_cap` -- SFT KL `1.5475 > 0.430336` while TV `0.1329 <= 0.20`

### `Drypoint.ModularLipschitz` (4 theorems)

Bounds cumulative geometric step budgets under a contraction factor `gamma` and connects them to the default asymptotic logit (`0.082`) and KL (`0.003362`) ceilings.

- **Key definitions**: `DecayEnvelope`, `asymptoticLogitCeiling`, `defaultSleepEnvelope`.
- **Theorems**:
  1. `geom_sum_mul_one_sub`
  2. `finite_step_le_asymptotic`
  3. `default_asymptotic_logit_bound`
  4. `default_asymptotic_kl_bound`

### `Drypoint.MultiLayerLipschitz` (4 theorems)

Formalizes residual-network Lipschitz chain multiplication `prod_l (1 + alpha_l * L_l)` and paired promotion/retention gating so improvements cannot mask regressions on anchor tasks.

- **Key definitions**: `chainLipProduct`, `PairedGateEnvelope`, `PromoteGate`, `RetentionGate`.
- **Theorems**:
  1. `residual_product_ge_one`
  2. `residual_product_monotone`
  3. `equal_models_never_promoted`
  4. `retention_regression_blocks_promotion`

---

## Pillar 2: Subspace & FP32 Geometry (6 modules, 28 theorems)

These modules justify why null-space projection arithmetic uses IEEE-754 Binary32 rather than BF16, bound orthogonal LoRA accumulation and Stiefel contractions, and lower tensor graphs to Lipschitz chains.

### `Drypoint.NullSpaceFP32` (4 theorems)

Exact rational Higham rounding separation showing why Binary32 (`u = 2^-24`) stays inside the `1e-5` null-space residual cap while BF16 (`u = 2^-8`) violates it.

- **Key definitions**: `unitRoundoff32`, `unitRoundoffBF16`, `gammaFactor32`, `NullSpaceResidualBounded`.
- **Theorems**:
  1. `unitRoundoff32_pos`
  2. `fp32_within_null_eps`
  3. `bf16_violates_null_eps`
  4. `gammaFactor32_pos`

### `Drypoint.CoDeLoRA` (7 theorems)

Proves Pythagorean norm accumulation for orthogonal subspace updates, harmonic recurrence bounds, and strict excess drift when unprojected updates have positive overlap.

- **Key definitions**: `dot`, `normSq`, `harmonicNormRecurrence`.
- **Theorems**:
  1. `normSq_nonneg`
  2. `dot_comm`
  3. `normSq_linear_combo`
  4. `pythagorean_orthogonal`
  5. `harmonic_weighted_step_le_max`
  6. `harmonic_accumulation_bounded`
  7. `unprojected_positive_overlap_exceeds_orthogonal`

### `Drypoint.MuonOGD` (4 theorems)

Captures orthogonal-subspace primal-dual invariance, weak duality, and positivity of spectral RMS steps.

- **Key definitions**: `matDot`, `bilinearFactor`, `OrthogonalToSubspace`.
- **Theorems**:
  1. `dual_term_vanishes_on_orthogonal`
  2. `primal_dual_objective_invariance`
  3. `muon_ogd_weak_duality`
  4. `spectral_rms_step_pos`

### `Drypoint.StiefelLanding` (5 theorems)

Establishes fixed-point preservation, nonnegativity, and Q-linear contraction (`gamma = 1/3`) for iterative Stiefel-manifold landing steps.

- **Key definitions**: `landingGamma`, `landingGram`.
- **Theorems**:
  1. `landing_fixed_point`
  2. `landing_nonneg`
  3. `landing_contraction_above_one`
  4. `landing_contraction_below_one`
  5. `landing_strictly_reduces_defect`

### `Drypoint.TinyLoRASubspace` (4 theorems)

Proves algebraic linearity, zero-vector stability, and Cauchy-Schwarz entry bounds for low-rank subspace parameterizations.

- **Key definitions**: `tinyloraDelta`, `sumSq`.
- **Theorems**:
  1. `sumSq_nonneg`
  2. `tinylora_zero_v`
  3. `tinylora_scale`
  4. `tinylora_cauchy_schwarz`

### `Drypoint.TorchSSA` (4 theorems)

Pure-Lean SSA tensor graph lowering to residual Lipschitz chains with cumulative FP32 null-space residual tracking, keeping core `Drypoint/` independent of external tensor libraries.

- **Key definitions**: `OpKind`, `SSANode`, `SSAGraph`, `WellTypedChain`, `lowerToLipschitzChain`, `cumulativeNullResidual`.
- **Theorems**:
  1. `ssa_lowered_lip_ge_one`
  2. `ssa_cons_compose`
  3. `ssa_refinement_monotone`
  4. `cumulative_null_residual_le`

---

## Pillar 3: Statistical & Safety Gates (6 modules, 34 theorems)

These modules certify anytime-valid sequential hypothesis testing, speculative decoding exactness, prover-verifier game equilibrium, mechanistic metrics, off-policy masking, and sleep-cycle consolidation routing.

### `Drypoint.AnytimeEValue` (12 theorems)

Finite-horizon optional stopping, Markov bounds, Ville's inequality, sequential e-value alarm gating, and convex mixture-betting supermartingales.

- **Key definitions**: `ProbDist`, `expectation`, `IsEValue`, `runningProduct`, `SupermartingaleProcess`, `EValueSequentialGate`, `eProduct`.
- **Theorems**:
  1. `expectation_nonneg`
  2. `markov_evalue_bound`
  3. `runningProduct_nonneg`
  4. `supermartingale_expectation_le_one`
  5. `optional_stopping_bounded`
  6. `ville_finite_horizon`
  7. `evalue_alarm_blocks_commit`
  8. `unit_evalue_passes_gate`
  9. `bet_factor_nonneg`
  10. `single_step_supermartingale`
  11. `convex_mixture_evalue_le_one`
  12. `eproduct_nonneg`

### `Drypoint.FastPathKL` (4 theorems)

Proves quadratic softmax logit-shift monotonicity and the exact lossless speculative rejection sampling identity.

- **Key definitions**: `SoftmaxShiftBounded`, `LosslessRejectionIdentity`.
- **Theorems**:
  1. `softmax_shift_monotone`
  2. `mul_min_one_div`
  3. `min_add_max_sub`
  4. `lossless_rejection_sampling_exact`

### `Drypoint.PVGStackelberg` (3 theorems)

Connects Prover-Verifier Game completeness and soundness to Stackelberg equilibrium, showing how sneaky exploits break soundness and flip reward signs.

- **Key definitions**: `Complete`, `Sound`, `VerifierDominates`, `srcSign`.
- **Theorems**:
  1. `stackelberg_sound_complete_iff_equilibrium`
  2. `sneaky_exploit_refutes_soundness`
  3. `src_reward_sign_flip`

### `Drypoint.MechanisticSafety` (5 theorems)

Formalizes reparameterization-invariant Fisher-Rao IGS quadratic forms, unit-interval Delta-Crosscoder norm bounds, and monotonic CPR preservation.

- **Key definitions**: `igsQuadratic`.
- **Theorems**:
  1. `igs_nonneg`
  2. `igs_zero_delta`
  3. `igs_reparam_invariant`
  4. `delta_norm_in_unit_interval`
  5. `cpr_preservation_monotone`

### `Drypoint.OffPolicyMasking` (5 theorems)

Covers batch-32 speculative-decoding shutoff, draft depth capping, clipped DAPO importance-sampling ratio bounds, and zeroing of stale sequence weights.

- **Key definitions**: `specDraftDepth`, `clipRatio`, `offPolicyWeight`.
- **Theorems**:
  1. `batch_concurrency_shutoff`
  2. `spec_draft_depth_le_three`
  3. `clipped_is_ratio_bounded`
  4. `off_policy_mask_zeros_stale`
  5. `clipped_dapo_positive`

### `Drypoint.SleepConsolidation` (5 theorems)

Bounds quadratic IPO loss, models sleep-reset cycle budgets and deflation monotonicity, and guarantees episodic payloads are never baked parametrically.

- **Key definitions**: `ipoLoss`, `MemoryPayloadKind`, `MemoryRoute`, `routeMemory`.
- **Theorems**:
  1. `ipo_loss_nonneg`
  2. `ipo_zero_at_optimal_margin`
  3. `sleep_reset_restores_cycle_budget`
  4. `deflation_ratio_monotone`
  5. `episodic_never_baked_parametrically`

---

## Isolated Extensions (`extensions/`)

External floating-point, interval-arithmetic, and tensor-verification dependencies live in separate Lean `v4.36.0` workspaces under `extensions/`. None of these libraries are imported by core `Drypoint/`.

| Extension | File | External Dependency | Highlights |
| :--- | :--- | :--- | :--- |
| `FloatLib` | `extensions/floatlib/DrypointFloat.lean` | `FloatLib` (`float_decide`) | Kernel-verified IEEE-754 Binary32 addition (`binary32_add_matches_spec`), exact sum, orthogonal dot cancellation, and `1e-5` residual check |
| `LeanCert` | `extensions/leancert/DrypointCert.lean` | `LeanCert.Tactic` (`set_option leancert.trust "kernel"`) | Kernel-checked transcendental enclosures for `Real.log 2 < 7/10` and `Real.exp` over `[0, 1]` and `[0, 0.082]` without `native_decide` |
| `TorchLean` | `extensions/torchlean/DrypointTorch.lean` | `TorchLean.Verify.Tensor` | Optional re-export pairing `Drypoint.TorchSSA.lowerToLipschitzChain` with `TorchLean.CROWN.Box.isOrdered` |
