module

public import PaperLib.AlgebraicGeometry.AnalyticMinimalModel.LogDiscrepancy
public import Mathlib.Geometry.Convex.Cone.Pointed

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Elementary MMP Steps, Picard Rank Descent, and Ample Scaling Sequences

Each step of a minimal model program (MMP) with scaling of an ample or nef divisor is either a
divisorial contraction (decreasing the relative Picard rank by $1$) or a small flip (preserving
the relative Picard rank). Because the relative Picard rank is a natural number, only finitely
many divisorial contractions can occur along any MMP sequence, so every infinite MMP sequence
eventually consists exclusively of small flips with stabilized Picard rank.

Along a flip of a $(K_X + \Delta + t_0 H)$-trivial extremal ray with opposite-sign curve classes,
every scaling parameter $\mu < t_0$ pairs strictly positively with the flipped extremal curve
class, while regional log canonicity (`IsLogCanonicalOn`), Kawamata log terminality (`IsKltOn`),
and exceptional plt positivity (`IsPltExceptional`) transfer across MMP steps whenever log
discrepancies are non-decreasing and base-projected valuation centers do not expand. Any step at
which some valuation strictly increases its log discrepancy prevents all subsequent models from
revisiting the earlier discrepancy profile.

For a sequence of nef cones $\mathrm{Nef}(X_i) \subseteq V_i$ and scaling thresholds
$t_i = \inf\{\mu \ge 0 \mid D_i + \mu H_i \in \mathrm{Nef}(X_i)\}$ bounded above by the previous
threshold (`prevScalingThreshold`), we establish antitonicity, the conditional infimum formula,
monotone convergence to a limit in $[0, 1]$, infinite and finite minimal-model chamber selection,
exclusion of Mori fiber space rays for pseudo-effective divisors, and inductive preservation of
`IsPltExceptional` along active tie-breaking scaling stages.

## Main declarations

- `TauCeti.AlgebraicGeometry.MmpStepKind`, `TauCeti.AlgebraicGeometry.MmpStepKind.picardRankRel`:
  elementary MMP step kinds (`divisorial` vs `smallFlip`) and their Picard rank transition law.
- `TauCeti.AlgebraicGeometry.prevScalingThreshold`,
  `TauCeti.AlgebraicGeometry.IsScalingChamberSequence`: previous scaling threshold ($t_{-1} = 1$,
  $t_{i-1}$ for $i \ge 1$) and dependent nef-cone scaling chamber predicate across MMP stages.
- `TauCeti.AlgebraicGeometry.card_divisorial_add_picardRank_eq`,
  `TauCeti.AlgebraicGeometry.card_divisorial_le_picardRank_zero`,
  `TauCeti.AlgebraicGeometry.antitone_picardRank_of_picardRankRel`,
  `TauCeti.AlgebraicGeometry.exists_smallFlip_tail`: exact divisorial contraction count and
  eventual stabilization to a pure small-flip tail.
- `TauCeti.AlgebraicGeometry.neg_pairing_below_threshold`,
  `TauCeti.AlgebraicGeometry.flippedRay_pos_below_threshold`,
  `TauCeti.AlgebraicGeometry.IsLogCanonicalOn.of_logDiscrepancy_le`,
  `TauCeti.AlgebraicGeometry.IsKltOn.of_logDiscrepancy_le`,
  `TauCeti.AlgebraicGeometry.IsPltExceptional.of_logDiscrepancy_le`,
  `TauCeti.AlgebraicGeometry.ne_logDiscrepancy_of_strict_step`: opposite-sign flipped ray
  positivity, singularity transfer under discrepancy monotonicity, and no-cycling asymmetry.
- `TauCeti.AlgebraicGeometry.IsScalingChamberSequence.eq_sInf`,
  `TauCeti.AlgebraicGeometry.IsScalingChamberSequence.exists_tendsto`,
  `TauCeti.AlgebraicGeometry.IsScalingChamberSequence.exists_chamber_index_of_tendsto_zero`,
  `TauCeti.AlgebraicGeometry.IsScalingChamberSequence.exists_chamber_index_of_eq_zero`,
  `TauCeti.AlgebraicGeometry.not_exists_moriFiberRay_of_mem_pseudoEff`,
  `TauCeti.AlgebraicGeometry.not_exists_moriFiberRay_of_iterated_pushforward`,
  `TauCeti.AlgebraicGeometry.isPltExceptional_stage_of_lt_prevScalingThreshold`: infimum formula,
  monotone convergence, chamber selection, Mori-fiber exclusion, and active-stage plt preservation.
- `TauCeti.AlgebraicGeometry.finTwoEffectiveCone`,
  `TauCeti.AlgebraicGeometry.geomHalfThreshold`,
  `TauCeti.AlgebraicGeometry.isScalingChamberSequence_finTwoGeom`,
  `TauCeti.AlgebraicGeometry.not_isScalingChamberSequence_const_two`: nontrivial geometric scaling
  chamber witnesses on `RealWeilDivisor (Fin 2)`.
-/

@[expose] public section

namespace TauCeti.AlgebraicGeometry

/-! ### Part 1: Elementary MMP Step Kinds, Picard Rank Transitions, and Scaling Chambers -/

/-- Classification of elementary birational steps of a minimal model program into divisorial
contractions and small flips. -/
inductive MmpStepKind : Type
  /-- A divisorial contraction, decreasing the relative Picard rank by $1$. -/
  | divisorial
  /-- A small flip, preserving the relative Picard rank. -/
  | smallFlip
  deriving DecidableEq, Repr

/-- `MmpStepKind` has two distinct constructors and is therefore nontrivial. -/
instance instNontrivialMmpStepKind : Nontrivial MmpStepKind :=
  ⟨⟨.divisorial, .smallFlip, by decide⟩⟩

/-- Relative Picard rank transition relation across an elementary MMP step of kind `k`: a
divisorial contraction satisfies $\rho_1 + 1 = \rho_0$, whereas a small flip preserves
$\rho_1 = \rho_0$. -/
def MmpStepKind.picardRankRel (k : MmpStepKind) (ρ₀ ρ₁ : ℕ) : Prop :=
  match k with
  | .divisorial => ρ₁ + 1 = ρ₀
  | .smallFlip => ρ₁ = ρ₀

/-- Definitional unfolding of `MmpStepKind.picardRankRel` by case analysis on the step kind `k`. -/
lemma MmpStepKind.picardRankRel_def (k : MmpStepKind) (ρ₀ ρ₁ : ℕ) :
    k.picardRankRel ρ₀ ρ₁ = match k with
      | .divisorial => ρ₁ + 1 = ρ₀
      | .smallFlip => ρ₁ = ρ₀ := rfl

/-- A divisorial contraction satisfies `MmpStepKind.picardRankRel` from $\rho_0$ to $\rho_1$ if and
only if $\rho_1 + 1 = \rho_0$. -/
@[simp, grind =]
lemma MmpStepKind.picardRankRel_divisorial (ρ₀ ρ₁ : ℕ) :
    MmpStepKind.divisorial.picardRankRel ρ₀ ρ₁ ↔ ρ₁ + 1 = ρ₀ := Iff.rfl

/-- A small flip satisfies `MmpStepKind.picardRankRel` from $\rho_0$ to $\rho_1$ if and only if
$\rho_1 = \rho_0$. -/
@[simp, grind =]
lemma MmpStepKind.picardRankRel_smallFlip (ρ₀ ρ₁ : ℕ) :
    MmpStepKind.smallFlip.picardRankRel ρ₀ ρ₁ ↔ ρ₁ = ρ₀ := Iff.rfl

/-- Every elementary MMP step is non-increasing on the relative Picard rank. -/
theorem MmpStepKind.picardRank_le_of_picardRankRel {k : MmpStepKind} {ρ₀ ρ₁ : ℕ}
    (h : k.picardRankRel ρ₀ ρ₁) : ρ₁ ≤ ρ₀ := by
  cases k
  · rw [picardRankRel_divisorial] at h; omega
  · rw [picardRankRel_smallFlip] at h; omega

/-- Any elementary MMP step that preserves the relative Picard rank is a small flip. -/
theorem MmpStepKind.eq_smallFlip_of_picardRank_eq {k : MmpStepKind} {ρ₀ ρ₁ : ℕ}
    (hrel : k.picardRankRel ρ₀ ρ₁) (heq : ρ₁ = ρ₀) : k = .smallFlip := by
  cases k
  · rw [picardRankRel_divisorial] at hrel; omega
  · rfl

/-- Under `MmpStepKind.picardRankRel`, the relative Picard rank strictly drops if and only if the
step is a divisorial contraction. -/
theorem MmpStepKind.picardRank_lt_iff_eq_divisorial {k : MmpStepKind} {ρ₀ ρ₁ : ℕ}
    (hrel : k.picardRankRel ρ₀ ρ₁) : ρ₁ < ρ₀ ↔ k = .divisorial := by
  cases k
  · rw [picardRankRel_divisorial] at hrel; simp [← hrel]
  · rw [picardRankRel_smallFlip] at hrel; simp [hrel]

/-- Previous scaling threshold along an MMP with scaling: $t_{-1} = 1$ at index $0$, and $t_i$ at
index $i + 1$. -/
def prevScalingThreshold (t : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => t i

/-- Definitional unfolding of `prevScalingThreshold` by case analysis on the stage index `i`. -/
lemma prevScalingThreshold_def (t : ℕ → ℝ) (i : ℕ) :
    prevScalingThreshold t i = match i with | 0 => 1 | j + 1 => t j := by
  cases i <;> rfl

/-- At stage $0$, the previous scaling threshold is $1$. -/
@[simp, grind =]
lemma prevScalingThreshold_zero (t : ℕ → ℝ) : prevScalingThreshold t 0 = 1 := rfl

/-- At stage $i + 1$, the previous scaling threshold is $t_i$. -/
@[simp, grind =]
lemma prevScalingThreshold_succ (t : ℕ → ℝ) (i : ℕ) :
    prevScalingThreshold t (i + 1) = t i := rfl

/-- Dependent nef-cone scaling chamber condition across a sequence of real vector spaces $V_i$:
at every stage $i$, $0 \le t_i \le t_{i-1}$, $D_i + \mu H_i \in \mathrm{nef}_i$ throughout the
closed chamber $[t_i, t_{i-1}]$, and $D_i + \mu H_i \notin \mathrm{nef}_i$ for $0 \le \mu < t_i$. -/
def IsScalingChamberSequence {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    (nef : ∀ i, PointedCone ℝ (V i)) (D H : ∀ i, V i) (t : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, 0 ≤ t i ∧ t i ≤ prevScalingThreshold t i ∧
    (∀ μ : ℝ, t i ≤ μ → μ ≤ prevScalingThreshold t i → D i + μ • H i ∈ nef i) ∧
    (∀ μ : ℝ, 0 ≤ μ → μ < t i → D i + μ • H i ∉ nef i)

/-- Expansion of `IsScalingChamberSequence` into stagewise threshold bounds, closed-chamber nef
membership, and strict non-membership below each threshold. -/
@[grind =]
lemma isScalingChamberSequence_iff {V : ℕ → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℝ (V i)] {nef : ∀ i, PointedCone ℝ (V i)} {D H : ∀ i, V i} {t : ℕ → ℝ} :
    IsScalingChamberSequence nef D H t ↔
      ∀ i : ℕ, 0 ≤ t i ∧ t i ≤ prevScalingThreshold t i ∧
        (∀ μ : ℝ, t i ≤ μ → μ ≤ prevScalingThreshold t i → D i + μ • H i ∈ nef i) ∧
        (∀ μ : ℝ, 0 ≤ μ → μ < t i → D i + μ • H i ∉ nef i) := Iff.rfl

/-! ### Part 2: Divisorial Contraction Count Identity and Eventual Small-Flip Tail -/

/-- **Exact divisorial contraction count identity.** Over the first $N$ steps of an MMP sequence,
the number of divisorial contractions plus the $N$-th Picard rank equals the initial Picard rank
$\rho(X_0)$. -/
theorem card_divisorial_add_picardRank_eq {k : ℕ → MmpStepKind} {ρ : ℕ → ℕ} (N : ℕ)
    (hrel : ∀ i < N, (k i).picardRankRel (ρ i) (ρ (i + 1))) :
    ((Finset.range N).filter (fun i ↦ k i = .divisorial)).card + ρ N = ρ 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have ih' := ih fun i hi ↦ hrel i (Nat.lt_succ_of_lt hi)
    have hN := hrel N (Nat.lt_succ_self N)
    rw [Finset.range_add_one, Finset.filter_insert]
    cases hk : k N
    · rw [hk, MmpStepKind.picardRankRel_divisorial] at hN
      simp only [↓reduceIte, Finset.mem_filter, Finset.mem_range, lt_self_iff_false, false_and,
        not_false_eq_true, Finset.card_insert_of_notMem]
      omega
    · rw [hk, MmpStepKind.picardRankRel_smallFlip] at hN
      simp only [reduceCtorEq, ↓reduceIte]
      omega

/-- **Global bound on divisorial contractions.** In any finite prefix of $N$ MMP steps, at most
$\rho(X_0)$ divisorial contractions can occur. -/
theorem card_divisorial_le_picardRank_zero {k : ℕ → MmpStepKind} {ρ : ℕ → ℕ} (N : ℕ)
    (hrel : ∀ i < N, (k i).picardRankRel (ρ i) (ρ (i + 1))) :
    ((Finset.range N).filter (fun i ↦ k i = .divisorial)).card ≤ ρ 0 := by
  have h := card_divisorial_add_picardRank_eq N hrel
  omega

/-- Antitonicity of the Picard rank sequence along an infinite MMP sequence. -/
theorem antitone_picardRank_of_picardRankRel {k : ℕ → MmpStepKind} {ρ : ℕ → ℕ}
    (hrel : ∀ i : ℕ, (k i).picardRankRel (ρ i) (ρ (i + 1))) : Antitone ρ :=
  antitone_nat_of_succ_le fun i ↦ MmpStepKind.picardRank_le_of_picardRankRel (hrel i)

/-- **Eventual small-flip tail.** Along any infinite MMP sequence satisfying
`MmpStepKind.picardRankRel`, there exists an index $i_0$ after which every step is a small flip and
the relative Picard rank stabilizes at $\rho(X_{i_0})$. -/
theorem exists_smallFlip_tail {k : ℕ → MmpStepKind} {ρ : ℕ → ℕ}
    (hrel : ∀ i : ℕ, (k i).picardRankRel (ρ i) (ρ (i + 1))) :
    ∃ i₀ : ℕ, ∀ i : ℕ, i₀ ≤ i → k i = .smallFlip ∧ ρ i = ρ i₀ := by
  have hanti : Antitone ρ := antitone_picardRank_of_picardRankRel hrel
  have hne : ∃ n : ℕ, ∃ i : ℕ, ρ i = n := ⟨ρ 0, 0, rfl⟩
  classical
  let m := Nat.find hne
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ℕ, ρ i₀ = m := Nat.find_spec hne
  refine ⟨i₀, fun i hi ↦ ?_⟩
  have hle : ρ i ≤ m := hi₀ ▸ hanti hi
  have hge : m ≤ ρ i := Nat.find_min' hne ⟨i, rfl⟩
  have hρi : ρ i = ρ i₀ := by omega
  have hρsucc : ρ (i + 1) = ρ i := by
    have hle' : ρ (i + 1) ≤ m := hi₀ ▸ hanti (Nat.le_succ_of_le hi)
    have hge' : m ≤ ρ (i + 1) := Nat.find_min' hne ⟨i + 1, rfl⟩
    omega
  exact ⟨MmpStepKind.eq_smallFlip_of_picardRank_eq (hrel i) hρsucc, hρi⟩

/-! ### Part 3: Flipped Ray Positivity, Singularity Monotonicity, and No-Cycling Asymmetry -/

/-- If $\gamma_0(D_0 + t_0 H_0) = 0$ and $\gamma_0(H_0) > 0$, then every parameter $\mu < t_0$
makes $\gamma_0(D_0 + \mu H_0) < 0$. -/
theorem neg_pairing_below_threshold {V₀ : Type*} [AddCommGroup V₀] [Module ℝ V₀]
    {γ₀ : V₀ →ₗ[ℝ] ℝ} {D₀ H₀ : V₀} {t₀ μ : ℝ}
    (hsup : γ₀ (D₀ + t₀ • H₀) = 0) (hH : 0 < γ₀ H₀) (hlt : μ < t₀) :
    γ₀ (D₀ + μ • H₀) < 0 := by
  have h1 : γ₀ (D₀ + μ • H₀) = γ₀ (D₀ + t₀ • H₀) - (t₀ - μ) * γ₀ H₀ := by
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  rw [h1, hsup, zero_sub, neg_lt_zero]
  exact mul_pos (sub_pos.mpr hlt) hH

/-- **Opposite-sign flipped ray positivity below the scaling threshold.** Let $\mathrm{push} :
V_0 \to V_1$ reverse the sign of negative $\gamma_0$-pairings onto a flipped curve functional
$\gamma_1$. If $\gamma_0(D_0 + t_0 H_0) = 0$ and $\gamma_0(H_0) > 0$, then for every $\mu < t_0$
the pushed-forward scaled class $\mathrm{push}(D_0) + \mu\,\mathrm{push}(H_0)$ pairs strictly
positively with $\gamma_1$. -/
theorem flippedRay_pos_below_threshold {V₀ V₁ : Type*}
    [AddCommGroup V₀] [Module ℝ V₀] [AddCommGroup V₁] [Module ℝ V₁]
    {push : V₀ →ₗ[ℝ] V₁} {γ₀ : V₀ →ₗ[ℝ] ℝ} {γ₁ : V₁ →ₗ[ℝ] ℝ}
    {D₀ H₀ : V₀} {t₀ μ : ℝ}
    (hopp : ∀ v : V₀, γ₀ v < 0 → 0 < γ₁ (push v))
    (hsup : γ₀ (D₀ + t₀ • H₀) = 0) (hH : 0 < γ₀ H₀) (hlt : μ < t₀) :
    0 < γ₁ (push D₀ + μ • push H₀) := by
  have hneg : γ₀ (D₀ + μ • H₀) < 0 := neg_pairing_below_threshold hsup hH hlt
  have hpush : push (D₀ + μ • H₀) = push D₀ + μ • push H₀ := by
    rw [map_add, map_smul]
  rw [← hpush]
  exact hopp (D₀ + μ • H₀) hneg

/-- Transfer of regional log canonicity over $W \subseteq Y$ across a birational step whose
base-projected valuation centers do not expand and whose log discrepancies do not decrease. -/
theorem IsLogCanonicalOn.of_logDiscrepancy_le {X₀ X₁ Y E I₀ I₁ : Type*}
    {S : Set E} {center₀ : E → Set X₀} {center₁ : E → Set X₁}
    {g₀ : X₀ → Y} {g₁ : X₁ → Y}
    {a₀ a₁ : E → ℝ}
    {mult₀ : E → (RealWeilDivisor I₀ →ₗ[ℝ] ℝ)}
    {mult₁ : E → (RealWeilDivisor I₁ →ₗ[ℝ] ℝ)}
    {Δ₀ : RealWeilDivisor I₀} {Δ₁ : RealWeilDivisor I₁} {W : Set Y}
    (hlc : IsLogCanonicalOn S center₀ a₀ mult₀ Δ₀ (g₀ ⁻¹' W))
    (hcenter : ∀ e ∈ S, g₁ '' center₁ e ⊆ g₀ '' center₀ e)
    (hle : ∀ e ∈ S, logDiscrepancy a₀ mult₀ Δ₀ e ≤ logDiscrepancy a₁ mult₁ Δ₁ e) :
    IsLogCanonicalOn S center₁ a₁ mult₁ Δ₁ (g₁ ⁻¹' W) := by
  rw [isLogCanonicalOn_iff] at hlc ⊢
  intro e he ⟨x₁, hx₁_c, hx₁_W⟩
  obtain ⟨x₀, hx₀_c, hx₀_eq⟩ := hcenter e he ⟨x₁, hx₁_c, rfl⟩
  have hx₀_W : x₀ ∈ g₀ ⁻¹' W := by
    change g₀ x₀ ∈ W
    rw [hx₀_eq]
    exact hx₁_W
  exact (hlc e he ⟨x₀, hx₀_c, hx₀_W⟩).trans (hle e he)

/-- Transfer of regional klt singularities over $W \subseteq Y$ across a birational step whose
base-projected valuation centers do not expand and whose log discrepancies do not decrease. -/
theorem IsKltOn.of_logDiscrepancy_le {X₀ X₁ Y E I₀ I₁ : Type*}
    {S : Set E} {center₀ : E → Set X₀} {center₁ : E → Set X₁}
    {g₀ : X₀ → Y} {g₁ : X₁ → Y}
    {a₀ a₁ : E → ℝ}
    {mult₀ : E → (RealWeilDivisor I₀ →ₗ[ℝ] ℝ)}
    {mult₁ : E → (RealWeilDivisor I₁ →ₗ[ℝ] ℝ)}
    {Δ₀ : RealWeilDivisor I₀} {Δ₁ : RealWeilDivisor I₁} {W : Set Y}
    (hklt : IsKltOn S center₀ a₀ mult₀ Δ₀ (g₀ ⁻¹' W))
    (hcenter : ∀ e ∈ S, g₁ '' center₁ e ⊆ g₀ '' center₀ e)
    (hle : ∀ e ∈ S, logDiscrepancy a₀ mult₀ Δ₀ e ≤ logDiscrepancy a₁ mult₁ Δ₁ e) :
    IsKltOn S center₁ a₁ mult₁ Δ₁ (g₁ ⁻¹' W) := by
  rw [isKltOn_iff] at hklt ⊢
  intro e he ⟨x₁, hx₁_c, hx₁_W⟩
  obtain ⟨x₀, hx₀_c, hx₀_eq⟩ := hcenter e he ⟨x₁, hx₁_c, rfl⟩
  have hx₀_W : x₀ ∈ g₀ ⁻¹' W := by
    change g₀ x₀ ∈ W
    rw [hx₀_eq]
    exact hx₁_W
  exact (hklt e he ⟨x₀, hx₀_c, hx₀_W⟩).trans_le (hle e he)

/-- Transfer of `IsPltExceptional` for $\mathrm{exc} \subseteq S$ under non-decreasing log
discrepancies across $S$. -/
theorem IsPltExceptional.of_logDiscrepancy_le {E I₀ I₁ : Type*}
    {S exc : Set E} {a₀ a₁ : E → ℝ}
    {mult₀ : E → (RealWeilDivisor I₀ →ₗ[ℝ] ℝ)}
    {mult₁ : E → (RealWeilDivisor I₁ →ₗ[ℝ] ℝ)}
    {Δ₀ : RealWeilDivisor I₀} {Δ₁ : RealWeilDivisor I₁}
    (hplt : IsPltExceptional S exc a₀ mult₀ Δ₀)
    (hexc : exc ⊆ S)
    (hle : ∀ e ∈ S, logDiscrepancy a₀ mult₀ Δ₀ e ≤ logDiscrepancy a₁ mult₁ Δ₁ e) :
    IsPltExceptional S exc a₁ mult₁ Δ₁ := by
  rw [isPltExceptional_iff] at hplt ⊢
  exact ⟨fun e he ↦ (hplt.1 e he).trans (hle e he),
    fun e he ↦ (hplt.2 e he).trans_le (hle e (hexc he))⟩

/-- **No-cycling discrepancy asymmetry.** Along a sequence of pairs whose log discrepancies on $S$
are stepwise non-decreasing, if some valuation $e^* \in S$ experiences a strict discrepancy
increase at step $i_0$, then at every later stage $j > i_0$ its log discrepancy remains strictly
above the stage-$i_0$ value and the restricted discrepancy function on $S$ cannot cycle back to
stage $i_0$. -/
theorem ne_logDiscrepancy_of_strict_step {E : Type*} {I : ℕ → Type*}
    {S : Set E} {a : ℕ → E → ℝ}
    {mult : ∀ i, E → (RealWeilDivisor (I i) →ₗ[ℝ] ℝ)}
    {Δ : ∀ i, RealWeilDivisor (I i)}
    (hmono : ∀ i : ℕ, ∀ e ∈ S,
      logDiscrepancy (a i) (mult i) (Δ i) e ≤
        logDiscrepancy (a (i + 1)) (mult (i + 1)) (Δ (i + 1)) e)
    {i₀ : ℕ} {eStar : E} (heStar : eStar ∈ S)
    (hstrict : logDiscrepancy (a i₀) (mult i₀) (Δ i₀) eStar <
      logDiscrepancy (a (i₀ + 1)) (mult (i₀ + 1)) (Δ (i₀ + 1)) eStar)
    {j : ℕ} (hj : i₀ < j) :
    logDiscrepancy (a i₀) (mult i₀) (Δ i₀) eStar <
      logDiscrepancy (a j) (mult j) (Δ j) eStar ∧
    (fun e : S ↦ logDiscrepancy (a j) (mult j) (Δ j) e.val) ≠
      (fun e : S ↦ logDiscrepancy (a i₀) (mult i₀) (Δ i₀) e.val) := by
  have hmono_le : ∀ m n : ℕ, m ≤ n →
      logDiscrepancy (a m) (mult m) (Δ m) eStar ≤ logDiscrepancy (a n) (mult n) (Δ n) eStar := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | @step k _ ih => exact ih.trans (hmono k eStar heStar)
  have hlt : logDiscrepancy (a i₀) (mult i₀) (Δ i₀) eStar <
      logDiscrepancy (a j) (mult j) (Δ j) eStar :=
    hstrict.trans_le (hmono_le (i₀ + 1) j (Nat.succ_le_of_lt hj))
  exact ⟨hlt, fun heq ↦ hlt.ne' (congrFun heq ⟨eStar, heStar⟩)⟩

/-! ### Part 4: Scaling Threshold Infimum, Convergence, Chamber Selection, and Termination -/

section ScalingChambers

variable {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
  {nef : ∀ i, PointedCone ℝ (V i)} {D H : ∀ i, V i} {t : ℕ → ℝ}

/-- Every scaling threshold $t_i$ is nonnegative. -/
theorem IsScalingChamberSequence.nonneg (h : IsScalingChamberSequence nef D H t) (i : ℕ) :
    0 ≤ t i := (h i).1

/-- Every scaling threshold is bounded above by the previous scaling threshold. -/
theorem IsScalingChamberSequence.le_prev (h : IsScalingChamberSequence nef D H t) (i : ℕ) :
    t i ≤ prevScalingThreshold t i := (h i).2.1

/-- Antitonicity $t_0 \ge t_1 \ge t_2 \ge \cdots$ of the scaling thresholds. -/
theorem IsScalingChamberSequence.antitone (h : IsScalingChamberSequence nef D H t) :
    Antitone t :=
  antitone_nat_of_succ_le fun i ↦ h.le_prev (i + 1)

/-- Every scaling threshold satisfies $t_i \le 1$. -/
theorem IsScalingChamberSequence.le_one (h : IsScalingChamberSequence nef D H t) (i : ℕ) :
    t i ≤ 1 :=
  (h.antitone (Nat.zero_le i)).trans (h.le_prev 0)

/-- At the lower endpoint $\mu = t_i$ of the $i$-th chamber, $D_i + t_i H_i$ is nef. -/
theorem IsScalingChamberSequence.mem_nef_self (h : IsScalingChamberSequence nef D H t) (i : ℕ) :
    D i + t i • H i ∈ nef i :=
  (h i).2.2.1 (t i) le_rfl (h.le_prev i)

/-- At the upper endpoint $\mu = t_{i-1}$ of the $i$-th chamber, $D_i + t_{i-1} H_i$ is nef. -/
theorem IsScalingChamberSequence.mem_nef_prev (h : IsScalingChamberSequence nef D H t) (i : ℕ) :
    D i + prevScalingThreshold t i • H i ∈ nef i :=
  (h i).2.2.1 (prevScalingThreshold t i) (h.le_prev i) le_rfl

/-- **Nef threshold infimum formula.** At every stage $i$, the set of nonnegative nef scaling
parameters $\{\mu \ge 0 \mid D_i + \mu H_i \in \mathrm{nef}_i\}$ is nonempty and bounded below, and
$t_i$ equals its greatest lower bound `sInf`. -/
theorem IsScalingChamberSequence.eq_sInf (h : IsScalingChamberSequence nef D H t) (i : ℕ) :
    Set.Nonempty {μ : ℝ | 0 ≤ μ ∧ D i + μ • H i ∈ nef i} ∧
      BddBelow {μ : ℝ | 0 ≤ μ ∧ D i + μ • H i ∈ nef i} ∧
      t i = sInf {μ : ℝ | 0 ≤ μ ∧ D i + μ • H i ∈ nef i} := by
  let S : Set ℝ := {μ : ℝ | 0 ≤ μ ∧ D i + μ • H i ∈ nef i}
  have hne : S.Nonempty := ⟨t i, h.nonneg i, h.mem_nef_self i⟩
  have hbdd : BddBelow S := ⟨0, fun _ hμ ↦ hμ.1⟩
  refine ⟨hne, hbdd, le_antisymm ?_ (csInf_le hbdd ⟨h.nonneg i, h.mem_nef_self i⟩)⟩
  refine le_csInf hne fun μ ⟨hμ0, hμnef⟩ ↦ ?_
  by_contra! hlt
  exact (h i).2.2.2 μ hμ0 hlt hμnef

/-- **Monotone convergence of scaling thresholds.** Every scaling chamber sequence $t_i$ converges
as $i \to \infty$ to a limit $t_{\lim} \in [0, 1]$. -/
theorem IsScalingChamberSequence.exists_tendsto (h : IsScalingChamberSequence nef D H t) :
    ∃ t_lim ∈ Set.Icc (0 : ℝ) 1, Filter.Tendsto t Filter.atTop (nhds t_lim) := by
  have hbdd : BddBelow (Set.range t) := ⟨0, by rintro _ ⟨i, rfl⟩; exact h.nonneg i⟩
  refine ⟨⨅ i, t i, ⟨le_ciInf fun i ↦ h.nonneg i, (ciInf_le hbdd 0).trans (h.le_one 0)⟩,
    tendsto_atTop_ciInf h.antitone hbdd⟩

/-- Helper selecting the minimal chamber index $i \in [i_0, N]$ with $t_i \le \mu$. -/
private lemma exists_chamber_index_of_exists_le
    (h : IsScalingChamberSequence nef D H t)
    {N i₀ : ℕ} (hi₀N : i₀ ≤ N) {μ : ℝ} (htN : t N ≤ μ)
    (hμ_le : μ ≤ prevScalingThreshold t i₀) :
    ∃ i : ℕ, i₀ ≤ i ∧ i ≤ N ∧ t i ≤ μ ∧ μ ≤ prevScalingThreshold t i ∧
      D i + μ • H i ∈ nef i := by
  classical
  have hex : ∃ n : ℕ, i₀ ≤ n ∧ t n ≤ μ := ⟨N, hi₀N, htN⟩
  obtain ⟨hi₀, hti⟩ := Nat.find_spec hex
  have hiN : Nat.find hex ≤ N := Nat.find_min' hex ⟨hi₀N, htN⟩
  have hprev : μ ≤ prevScalingThreshold t (Nat.find hex) := by
    rcases eq_or_lt_of_le hi₀ with heq | hlt
    · rw [← heq]; exact hμ_le
    · cases hm : Nat.find hex with
      | zero => omega
      | succ j =>
        rw [prevScalingThreshold_succ]
        have hj_lt : j < Nat.find hex := hm ▸ Nat.lt_succ_self j
        have hj_ge : i₀ ≤ j := by omega
        have hnot : ¬ (i₀ ≤ j ∧ t j ≤ μ) := Nat.find_min hex hj_lt
        exact (lt_of_not_ge fun hle ↦ hnot ⟨hj_ge, hle⟩).le
  exact ⟨Nat.find hex, hi₀, hiN, hti, hprev, (h (Nat.find hex)).2.2.1 μ hti hprev⟩

/-- **Infinite chamber selection when $t_i \to 0$.** If $t_i \to 0$, then for every starting index
$i_0$ and every parameter $0 < \mu \le t_{i_0 - 1}$, there exists $i \ge i_0$ such that $\mu$ lies
in the $i$-th scaling chamber $[t_i, t_{i-1}]$ and $D_i + \mu H_i \in \mathrm{nef}_i$. -/
theorem IsScalingChamberSequence.exists_chamber_index_of_tendsto_zero
    (h : IsScalingChamberSequence nef D H t)
    (ht0 : Filter.Tendsto t Filter.atTop (nhds 0))
    {i₀ : ℕ} {μ : ℝ} (hμ_pos : 0 < μ) (hμ_le : μ ≤ prevScalingThreshold t i₀) :
    ∃ i : ℕ, i₀ ≤ i ∧ t i ≤ μ ∧ μ ≤ prevScalingThreshold t i ∧ D i + μ • H i ∈ nef i := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp ht0).2 μ hμ_pos)
  obtain ⟨i, hi₀, -, hti, hprev, hnef⟩ := exists_chamber_index_of_exists_le h
    (le_max_left i₀ M) ((hM (max i₀ M) (le_max_right i₀ M)).le) hμ_le
  exact ⟨i, hi₀, hti, hprev, hnef⟩

/-- **Finite minimal-model chamber selection when $t_N = 0$.** If the scaling threshold reaches
$t_N = 0$ at stage $N$, then for every $i_0 \le N$ and every $0 \le \mu \le t_{i_0 - 1}$, there
exists a stage $i$ with $i_0 \le i \le N$ such that $t_i \le \mu \le t_{i-1}$ and
$D_i + \mu H_i \in \mathrm{nef}_i$. -/
theorem IsScalingChamberSequence.exists_chamber_index_of_eq_zero
    (h : IsScalingChamberSequence nef D H t)
    {N i₀ : ℕ} (htN : t N = 0) (hi₀N : i₀ ≤ N)
    {μ : ℝ} (hμ_nonneg : 0 ≤ μ) (hμ_le : μ ≤ prevScalingThreshold t i₀) :
    ∃ i : ℕ, i₀ ≤ i ∧ i ≤ N ∧ t i ≤ μ ∧ μ ≤ prevScalingThreshold t i ∧
      D i + μ • H i ∈ nef i :=
  exists_chamber_index_of_exists_le h hi₀N (htN ▸ hμ_nonneg) hμ_le

end ScalingChambers

/-- **Exclusion of Mori fiber termination for pseudo-effective classes.** If $D \in P$ lies in a
pseudo-effective subset $P \subseteq W$, no curve functional $\gamma : W \to \mathbb{R}$ can be
simultaneously nonnegative on $P$ and strictly negative on $D$. -/
theorem not_exists_moriFiberRay_of_mem_pseudoEff {W : Type*} [AddCommGroup W] [Module ℝ W]
    {P : Set W} {D : W} (hD : D ∈ P) :
    ¬ ∃ γ : W →ₗ[ℝ] ℝ, (∀ v ∈ P, 0 ≤ γ v) ∧ γ D < 0 := by
  rintro ⟨γ, hP, hneg⟩
  exact hneg.not_ge (hP D hD)

/-- **Iterated pushforward exclusion of Mori fiber termination.** If $D_0 \in P_0$ is
pseudo-effective at stage $0$ and each birational pushforward preserves pseudo-effective classes
and maps $D_i$ to $D_{i+1}$, then $D_N \in P_N$ at every stage $N$ and no Mori fiber ray functional
can exist on $X_N$. -/
theorem not_exists_moriFiberRay_of_iterated_pushforward {V : ℕ → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    {P : ∀ i, Set (V i)} {D : ∀ i, V i}
    {push : ∀ i, V i →ₗ[ℝ] V (i + 1)}
    (hD0 : D 0 ∈ P 0)
    (hpush_P : ∀ i v, v ∈ P i → push i v ∈ P (i + 1))
    (hpush_D : ∀ i, push i (D i) = D (i + 1))
    (N : ℕ) :
    D N ∈ P N ∧ ¬ ∃ γ : V N →ₗ[ℝ] ℝ, (∀ v ∈ P N, 0 ≤ γ v) ∧ γ (D N) < 0 := by
  have hDN : D N ∈ P N := by
    induction N with
    | zero => exact hD0
    | succ k ih => rw [← hpush_D k]; exact hpush_P k (D k) ih
  exact ⟨hDN, not_exists_moriFiberRay_of_mem_pseudoEff hDN⟩

/-- **Inductive preservation of `IsPltExceptional` along active scaling stages.** Suppose `hch` is
a scaling chamber sequence, $(X_0, B_0)$ satisfies `IsPltExceptional` for $\mathrm{exc} \subseteq
S$, and for a tie-breaking parameter $\mu^*$, every step $j < k$ with $\mu^* < t_j$ is
non-decreasing on log discrepancies across $S$. Whenever $\mu^* < t_{k-1}$, antitonicity of $t$
forces $\mu^* < t_j$ for every $j < k$, and therefore $(X_k, B_k)$ still satisfies
`IsPltExceptional` on $(S, \mathrm{exc})$. -/
theorem isPltExceptional_stage_of_lt_prevScalingThreshold
    {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    {nef : ∀ i, PointedCone ℝ (V i)} {D H : ∀ i, V i} {t : ℕ → ℝ}
    (hch : IsScalingChamberSequence nef D H t)
    {E : Type*} {I : ℕ → Type*} {S exc : Set E}
    (hexc : exc ⊆ S)
    {a : ℕ → E → ℝ} {mult : ∀ i, E → (RealWeilDivisor (I i) →ₗ[ℝ] ℝ)}
    {B : ∀ i, RealWeilDivisor (I i)}
    (hplt0 : IsPltExceptional S exc (a 0) (mult 0) (B 0))
    {μStar : ℝ} {k : ℕ}
    (hstep : ∀ j < k, μStar < t j → ∀ e ∈ S,
      logDiscrepancy (a j) (mult j) (B j) e ≤
        logDiscrepancy (a (j + 1)) (mult (j + 1)) (B (j + 1)) e)
    (hμ : μStar < prevScalingThreshold t k) :
    (∀ j < k, μStar < t j) ∧ IsPltExceptional S exc (a k) (mult k) (B k) := by
  have hactive : ∀ j < k, μStar < t j := by
    intro j hjk
    cases k with
    | zero => omega
    | succ m =>
      rw [prevScalingThreshold_succ] at hμ
      exact hμ.trans_le (hch.antitone (Nat.le_of_lt_succ hjk))
  refine ⟨hactive, ?_⟩
  induction k with
  | zero => exact hplt0
  | succ m ih =>
    have hm_prev : μStar < prevScalingThreshold t m := by
      cases m with
      | zero =>
        rw [prevScalingThreshold_zero]
        exact (hactive 0 (Nat.zero_lt_succ 0)).trans_le (hch.le_prev 0)
      | succ n =>
        rw [prevScalingThreshold_succ]
        exact hactive n (Nat.lt_succ_of_lt (Nat.lt_succ_self n))
    have hplt_m : IsPltExceptional S exc (a m) (mult m) (B m) :=
      ih (fun j hjm ↦ hstep j (Nat.lt_succ_of_lt hjm))
        hm_prev
        (fun j hjm ↦ hactive j (Nat.lt_succ_of_lt hjm))
    exact hplt_m.of_logDiscrepancy_le hexc
      (hstep m (Nat.lt_succ_self m) (hactive m (Nat.lt_succ_self m)))

/-! ### Part 5: Concrete Nontrivial Geometric Scaling Witnesses on `RealWeilDivisor (Fin 2)` -/

section Witnesses

/-- The pointed effective cone $\{w \mid 0 \le w(0) \land 0 \le w(1)\}$ in the nontrivial space
`RealWeilDivisor (Fin 2)`. -/
def finTwoEffectiveCone : PointedCone ℝ (RealWeilDivisor (Fin 2)) where
  carrier := {w : RealWeilDivisor (Fin 2) | 0 ≤ w 0 ∧ 0 ≤ w 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, FunLike.coe_add, Pi.add_apply] at ha hb ⊢
    exact ⟨add_nonneg ha.1 hb.1, add_nonneg ha.2 hb.2⟩
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, FunLike.coe_smul, Pi.smul_apply] at hx ⊢
    exact ⟨mul_nonneg c.val_nonneg hx.1, mul_nonneg c.val_nonneg hx.2⟩

/-- A real Weil divisor on `Fin 2` belongs to `finTwoEffectiveCone` if and only if both of its
coordinates are nonnegative. -/
@[simp, grind =]
lemma mem_finTwoEffectiveCone_iff {w : RealWeilDivisor (Fin 2)} :
    w ∈ finTwoEffectiveCone ↔ 0 ≤ w 0 ∧ 0 ≤ w 1 := Iff.rfl

/-- Geometric scaling threshold sequence $t_i = (1 / 2)^{i + 1}$. -/
noncomputable def geomHalfThreshold (i : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (i + 1)

/-- Explicit formula for `geomHalfThreshold i` as $(1 / 2)^{i + 1}$. -/
lemma geomHalfThreshold_def (i : ℕ) : geomHalfThreshold i = (1 / 2 : ℝ) ^ (i + 1) := rfl

/-- Stage-$i$ divisor $D_i = -t_i [0]$ on `Fin 2`. -/
noncomputable def finTwoGeomBase (i : ℕ) : RealWeilDivisor (Fin 2) :=
  Finsupp.single 0 (-geomHalfThreshold i)

/-- Explicit formula for `finTwoGeomBase i` as the single-component divisor with coefficient
`-geomHalfThreshold i` at `0 : Fin 2`. -/
lemma finTwoGeomBase_def (i : ℕ) :
    finTwoGeomBase i = Finsupp.single 0 (-geomHalfThreshold i) := rfl

/-- The `0`-th coordinate of `finTwoGeomBase i` is `-geomHalfThreshold i`. -/
@[simp, grind =]
lemma finTwoGeomBase_apply_zero (i : ℕ) : finTwoGeomBase i 0 = -geomHalfThreshold i := by
  simp [finTwoGeomBase]

/-- The `1`-st coordinate of `finTwoGeomBase i` is `0`. -/
@[simp, grind =]
lemma finTwoGeomBase_apply_one (i : ℕ) : finTwoGeomBase i 1 = 0 := by
  rw [finTwoGeomBase, Finsupp.single_eq_of_ne (by decide)]

/-- Strictly positive scaling divisor $H = [0] + [1]$ on `Fin 2`. -/
noncomputable def finTwoGeomAmple : RealWeilDivisor (Fin 2) :=
  Finsupp.single 0 1 + Finsupp.single 1 1

/-- Explicit formula for `finTwoGeomAmple` as the divisor $[0] + [1]$ on `Fin 2`. -/
lemma finTwoGeomAmple_def : finTwoGeomAmple = Finsupp.single 0 1 + Finsupp.single 1 1 := rfl

/-- The `0`-th coordinate of `finTwoGeomAmple` is `1`. -/
@[simp, grind =]
lemma finTwoGeomAmple_apply_zero : finTwoGeomAmple 0 = 1 := by
  rw [finTwoGeomAmple, FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide), add_zero]

/-- The `1`-st coordinate of `finTwoGeomAmple` is `1`. -/
@[simp, grind =]
lemma finTwoGeomAmple_apply_one : finTwoGeomAmple 1 = 1 := by
  rw [finTwoGeomAmple, FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne (by decide),
    Finsupp.single_eq_same, zero_add]

/-- Positive nontrivial witness: the geometric threshold sequence $t_i = (1 / 2)^{i + 1}$ satisfies
`IsScalingChamberSequence` on `RealWeilDivisor (Fin 2)`. -/
theorem isScalingChamberSequence_finTwoGeom :
    IsScalingChamberSequence (fun _ : ℕ ↦ finTwoEffectiveCone) finTwoGeomBase
      (fun _ : ℕ ↦ finTwoGeomAmple) geomHalfThreshold := by
  intro i
  have hti_nonneg : 0 ≤ geomHalfThreshold i := by rw [geomHalfThreshold_def]; positivity
  have hle_prev : geomHalfThreshold i ≤ prevScalingThreshold geomHalfThreshold i := by
    cases i with
    | zero => rw [prevScalingThreshold_zero, geomHalfThreshold_def]; norm_num
    | succ j =>
      rw [prevScalingThreshold_succ, geomHalfThreshold_def, geomHalfThreshold_def, pow_succ]
      linarith [show 0 < (1 / 2 : ℝ) ^ (j + 1) by positivity]
  refine ⟨hti_nonneg, hle_prev, ?_, ?_⟩
  · intro μ hμ_ge _
    rw [mem_finTwoEffectiveCone_iff]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      finTwoGeomBase_apply_zero, finTwoGeomBase_apply_one,
      finTwoGeomAmple_apply_zero, finTwoGeomAmple_apply_one]
    exact ⟨by linarith, by linarith⟩
  · intro μ _ hμ_lt hmem
    rw [mem_finTwoEffectiveCone_iff] at hmem
    have h0 := hmem.1
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      finTwoGeomBase_apply_zero, finTwoGeomAmple_apply_zero] at h0
    linarith

/-- The geometric threshold witness $t_i = (1 / 2)^{i + 1}$ converges to $0$ as $i \to \infty$. -/
theorem tendsto_geomHalfThreshold :
    Filter.Tendsto geomHalfThreshold Filter.atTop (nhds 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (Filter.tendsto_add_atTop_nat 1)

/-- Negative nontrivial witness on `RealWeilDivisor (Fin 2)`: the constant sequence $t_i = 2$
violates $t_0 \le 1$ and therefore fails `IsScalingChamberSequence`. -/
theorem not_isScalingChamberSequence_const_two :
    ¬ IsScalingChamberSequence (fun _ : ℕ ↦ finTwoEffectiveCone) (fun _ ↦ 0)
      (fun _ ↦ finTwoGeomAmple) (fun _ ↦ 2) := by
  intro h
  have hle := h.le_prev 0
  rw [prevScalingThreshold_zero] at hle
  linarith

end Witnesses

end TauCeti.AlgebraicGeometry
