module

public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Finite-Graph Contact Semigroups, Self-Duality, FKG Association, Gate Bounds, and Factorization

On a finite simple graph $G = (V, E)$, infected configurations form `Finset V`, with generator
`ProbabilityTheory.contactGenerator` and Markov semigroup `ProbabilityTheory.contactSemigroup`.

## Main declarations
* `ProbabilityTheory.contactRecoveryJump`, `ProbabilityTheory.contactArrowJump`,
  `ProbabilityTheory.contactJumpRate`, `ProbabilityTheory.contactGenerator`,
  `ProbabilityTheory.contactSemigroup`, `ProbabilityTheory.coalescingHitting`,
  `ProbabilityTheory.contactSurvObs`, `ProbabilityTheory.bothInfectedObs`.
* `ProbabilityTheory.contactGenerator_coalescingHitting_comm`, `Monotone.contactSemigroup`,
  `ProbabilityTheory.contactSemigroup_coalescingHitting_comm`,
  `ProbabilityTheory.contactSemigroup_le_of_le`, `ProbabilityTheory.contactSemigroup_union_le`,
  `ProbabilityTheory.contactSemigroup_mul_ge_of_monotone`,
  `ProbabilityTheory.le_contactSemigroup_coalescingHitting_singleton`,
  `ProbabilityTheory.le_contactSemigroup_bothInfectedObs`,
  `ProbabilityTheory.exists_contactSemigroup_one_contactSurvObs_le`,
  `ProbabilityTheory.tendsto_contactSemigroup_contactSurvObs_atTop`.
* `ProbabilityTheory.restrictFinset`, `ProbabilityTheory.contactSemigroup_prod_blocks`,
  `ProbabilityTheory.contactSemigroup_spanningCoe_induce`, `SimpleGraph.Iso.contactSemigroup_eq`,
  `ProbabilityTheory.contactSemigroup_induce_contactSurvObs_le`,
  `SimpleGraph.Hom.contactSemigroup_contactSurvObs_le_of_injective`.
-/

@[expose] public section
noncomputable section
namespace ProbabilityTheory

section ElementaryJumps
variable {V : Type*}
/-- Elementary recovery jump map $\mathcal{J}^{\mathrm{rec}}_u(\xi) = \xi \setminus \{u\}$. -/
def contactRecoveryJump (u : V) (ξ : Finset V) : Finset V := by classical exact ξ.erase u

/-- Membership characterization for `contactRecoveryJump u ξ`. -/
@[simp, grind =] theorem mem_contactRecoveryJump {u x : V} {ξ : Finset V} :
    x ∈ contactRecoveryJump u ξ ↔ x ∈ ξ ∧ x ≠ u := by classical simp [contactRecoveryJump, and_comm]

/-- Definitional expansion of `contactRecoveryJump` as `Finset.erase`. -/
theorem contactRecoveryJump_def [DecidableEq V] (u : V) (ξ : Finset V) :
    contactRecoveryJump u ξ = ξ.erase u := by ext x; simp [and_comm]

/-- Every elementary recovery jump fixes $\emptyset$. -/
@[simp] theorem contactRecoveryJump_empty (u : V) :
    contactRecoveryJump u (∅ : Finset V) = ∅ := by ext x; simp

private theorem contactRecoveryJump_subset (u : V) (ξ : Finset V) : contactRecoveryJump u ξ ⊆ ξ :=
  fun _ hx ↦ (mem_contactRecoveryJump.mp hx).1

/-- Inclusion monotonicity of `contactRecoveryJump u`. -/
theorem contactRecoveryJump_mono (u : V) : Monotone (contactRecoveryJump u) := fun _ _ h _ hx ↦ by
  obtain ⟨hxξ, hxu⟩ := mem_contactRecoveryJump.mp hx; exact mem_contactRecoveryJump.mpr ⟨h hxξ, hxu⟩

/-- Binary union distributivity of `contactRecoveryJump u`. -/
theorem contactRecoveryJump_union [DecidableEq V] (u : V) (ξ₁ ξ₂ : Finset V) :
    contactRecoveryJump u (ξ₁ ∪ ξ₂) = contactRecoveryJump u ξ₁ ∪ contactRecoveryJump u ξ₂ := by
  ext x; simp [or_and_right]

/-- Elementary transmission jump map $\mathcal{J}^{\mathrm{arr}}_{G, u, v}(\xi)$ along $(u, v)$. -/
def contactArrowJump (G : SimpleGraph V) (u v : V) (ξ : Finset V) : Finset V := by
  classical exact if u ∈ ξ ∧ G.Adj u v then insert v ξ else ξ

/-- Membership characterization for `contactArrowJump G u v ξ`. -/
@[simp, grind =] theorem mem_contactArrowJump {G : SimpleGraph V} {u v x : V} {ξ : Finset V} :
    x ∈ contactArrowJump G u v ξ ↔ x ∈ ξ ∨ x = v ∧ u ∈ ξ ∧ G.Adj u v := by
  classical simp only [contactArrowJump]; split_ifs with h <;> simp [h]; tauto

/-- Definitional expansion of `contactArrowJump` as a conditional `insert`. -/
theorem contactArrowJump_def [DecidableEq V] (G : SimpleGraph V) (u v : V) [Decidable (G.Adj u v)]
    (ξ : Finset V) : contactArrowJump G u v ξ = if u ∈ ξ ∧ G.Adj u v then insert v ξ else ξ := by
  ext x; split_ifs with h <;> simp [h, or_comm]

/-- Every elementary transmission jump fixes $\emptyset$. -/
@[simp] theorem contactArrowJump_empty (G : SimpleGraph V) (u v : V) :
    contactArrowJump G u v (∅ : Finset V) = ∅ := by ext x; simp

private theorem subset_contactArrowJump (G : SimpleGraph V) (u v : V) (ξ : Finset V) :
    ξ ⊆ contactArrowJump G u v ξ := fun _ hx ↦ mem_contactArrowJump.mpr (Or.inl hx)

private theorem contactArrowJump_of_not_adj {G : SimpleGraph V} {u v : V} (h : ¬ G.Adj u v)
    (ξ : Finset V) : contactArrowJump G u v ξ = ξ := by ext x; simp [h]

/-- Inclusion monotonicity of `contactArrowJump G u v`. -/
theorem contactArrowJump_mono (G : SimpleGraph V) (u v : V) : Monotone (contactArrowJump G u v) :=
  fun _ _ h _ hx ↦ mem_contactArrowJump.mpr <| (mem_contactArrowJump.mp hx).imp
    (fun hx' ↦ h hx') (fun ⟨hx', hu, hadj⟩ ↦ ⟨hx', h hu, hadj⟩)

/-- Binary union distributivity of `contactArrowJump G u v`. -/
theorem contactArrowJump_union [DecidableEq V] (G : SimpleGraph V) (u v : V) (ξ₁ ξ₂ : Finset V) :
    contactArrowJump G u v (ξ₁ ∪ ξ₂) = contactArrowJump G u v ξ₁ ∪ contactArrowJump G u v ξ₂ := by
  ext x; simp only [mem_contactArrowJump, Finset.mem_union]; tauto

/-- Coalescing hitting kernel $H(\xi, \eta) = \mathbf{1}_{\{\xi \cap \eta \neq \emptyset\}}$. -/
def coalescingHitting (ξ η : Finset V) : ℝ := by classical exact if (ξ ∩ η).Nonempty then 1 else 0

/-- `coalescingHitting ξ η` equals $1$ if and only if $\xi$ and $\eta$ share a vertex. -/
theorem coalescingHitting_eq_one_iff {ξ η : Finset V} :
    coalescingHitting ξ η = 1 ↔ ∃ x, x ∈ ξ ∧ x ∈ η := by
  classical simp [coalescingHitting, Finset.Nonempty]

/-- `coalescingHitting ξ η` equals $0$ if and only if $\xi$ and $\eta$ are disjoint. -/
theorem coalescingHitting_eq_zero_iff {ξ η : Finset V} :
    coalescingHitting ξ η = 0 ↔ ∀ x ∈ ξ, x ∉ η := by
  classical simp [coalescingHitting, Finset.Nonempty]

/-- Definitional expansion of `coalescingHitting` under `[DecidableEq V]`. -/
theorem coalescingHitting_def [DecidableEq V] (ξ η : Finset V) :
    coalescingHitting ξ η = if (ξ ∩ η).Nonempty then 1 else 0 := by
  classical simp only [coalescingHitting, Finset.Nonempty, Finset.mem_inter]

private theorem coalescingHitting_eq_of_iff {ξ₁ η₁ ξ₂ η₂ : Finset V}
    (h : (∃ x, x ∈ ξ₁ ∧ x ∈ η₁) ↔ ∃ x, x ∈ ξ₂ ∧ x ∈ η₂) :
    coalescingHitting ξ₁ η₁ = coalescingHitting ξ₂ η₂ := by
  by_cases h₁ : ∃ x, x ∈ ξ₁ ∧ x ∈ η₁
  · rw [coalescingHitting_eq_one_iff.mpr h₁, coalescingHitting_eq_one_iff.mpr (h.mp h₁)]
  · have h₂ : ¬ ∃ x, x ∈ ξ₂ ∧ x ∈ η₂ := fun hc ↦ h₁ (h.mpr hc); push Not at h₁ h₂
    rw [coalescingHitting_eq_zero_iff.mpr h₁, coalescingHitting_eq_zero_iff.mpr h₂]

/-- Symmetry $H(\xi, \eta) = H(\eta, \xi)$ of `coalescingHitting`. -/
theorem coalescingHitting_comm (ξ η : Finset V) : coalescingHitting ξ η = coalescingHitting η ξ :=
  coalescingHitting_eq_of_iff ⟨fun ⟨x, h₁, h₂⟩ ↦ ⟨x, h₂, h₁⟩, fun ⟨x, h₁, h₂⟩ ↦ ⟨x, h₂, h₁⟩⟩

/-- `coalescingHitting` vanishes when its first argument is empty. -/
@[simp, grind =] theorem coalescingHitting_empty_left (η : Finset V) : coalescingHitting ∅ η = 0 :=
  coalescingHitting_eq_zero_iff.mpr fun _ hx ↦ absurd hx (Finset.notMem_empty _)

/-- `coalescingHitting` vanishes when its second argument is empty. -/
@[simp, grind =] theorem coalescingHitting_empty_right (ξ : Finset V) : coalescingHitting ξ ∅ = 0 :=
  coalescingHitting_eq_zero_iff.mpr fun _ _ ↦ Finset.notMem_empty _

/-- Nonnegativity $0 \le H(\xi, \eta)$ of `coalescingHitting`. -/
theorem coalescingHitting_nonneg (ξ η : Finset V) : 0 ≤ coalescingHitting ξ η := by
  classical dsimp only [coalescingHitting]; split_ifs <;> norm_num

/-- Upper bound $H(\xi, \eta) \le 1$ for `coalescingHitting`. -/
theorem coalescingHitting_le_one (ξ η : Finset V) : coalescingHitting ξ η ≤ 1 := by
  classical dsimp only [coalescingHitting]; split_ifs <;> norm_num

/-- Inclusion monotonicity of `coalescingHitting` in its first argument. -/
theorem coalescingHitting_mono_left (η : Finset V) :
    Monotone (fun ξ : Finset V ↦ coalescingHitting ξ η) := fun ξ₁ ξ₂ h₁₂ ↦ by
  dsimp only; by_cases h : ∃ x, x ∈ ξ₁ ∧ x ∈ η
  · obtain ⟨x, hx₁, hxη⟩ := h; rw [coalescingHitting_eq_one_iff.mpr ⟨x, hx₁, hxη⟩,
      coalescingHitting_eq_one_iff.mpr ⟨x, h₁₂ hx₁, hxη⟩]
  · push Not at h; rw [coalescingHitting_eq_zero_iff.mpr h]; exact coalescingHitting_nonneg ξ₂ η

/-- Inclusion monotonicity of `coalescingHitting` in its second argument. -/
theorem coalescingHitting_mono_right (ξ : Finset V) : Monotone (coalescingHitting ξ) := fun a b h ↦
  coalescingHitting_comm ξ a ▸ coalescingHitting_comm ξ b ▸ coalescingHitting_mono_left ξ h

private theorem coalescingHitting_singleton_right (ξ : Finset V) (v : V) :
    coalescingHitting ξ {v} = by classical exact if v ∈ ξ then 1 else 0 := by
  classical
  by_cases hv : v ∈ ξ
  · simp [hv, coalescingHitting_eq_one_iff.mpr ⟨v, hv, Finset.mem_singleton_self v⟩]
  · simp [hv, coalescingHitting_eq_zero_iff.mpr fun x hx hxv ↦
      hv ((show x = v from Finset.mem_singleton.mp hxv) ▸ hx)]

private theorem coalescingHitting_contactRecoveryJump (u : V) (ξ η : Finset V) :
    coalescingHitting (contactRecoveryJump u ξ) η = coalescingHitting ξ (contactRecoveryJump u η) :=
  coalescingHitting_eq_of_iff <| exists_congr fun _ ↦ by simp only [mem_contactRecoveryJump]; tauto

private theorem coalescingHitting_contactArrowJump (G : SimpleGraph V) (u v : V) (ξ η : Finset V) :
    coalescingHitting (contactArrowJump G u v ξ) η =
      coalescingHitting ξ (contactArrowJump G v u η) := by
  have aux {a b : V} {α β : Finset V} :
      (∃ x, x ∈ contactArrowJump G a b α ∧ x ∈ β) → ∃ x, x ∈ α ∧ x ∈ contactArrowJump G b a β := by
    rintro ⟨x, hx, hβ⟩; rcases mem_contactArrowJump.mp hx with hα | ⟨rfl, ha, hadj⟩ <;>
      [exact ⟨x, hα, mem_contactArrowJump.mpr (Or.inl hβ)⟩;
       exact ⟨a, ha, mem_contactArrowJump.mpr (Or.inr ⟨rfl, hβ, hadj.symm⟩)⟩]
  exact coalescingHitting_eq_of_iff
    ⟨aux, fun ⟨x, hξ, hη⟩ ↦ let ⟨y, hy₁, hy₂⟩ := aux ⟨x, hη, hξ⟩; ⟨y, hy₂, hy₁⟩⟩

/-- Survival observable $\mathbf{1}_{\mathrm{surv}}(\xi) = \mathbf{1}_{\{\xi \neq \emptyset\}}$. -/
def contactSurvObs (ξ : Finset V) : ℝ := by classical exact if ξ.Nonempty then 1 else 0

/-- Definitional expansion of `contactSurvObs`. -/
theorem contactSurvObs_def (ξ : Finset V) : contactSurvObs ξ = if ξ.Nonempty then 1 else 0 := by
  classical simp [contactSurvObs]

/-- The survival observable `contactSurvObs` vanishes on $\emptyset$. -/
@[simp, grind =] theorem contactSurvObs_empty : contactSurvObs (∅ : Finset V) = 0 := by
  rw [contactSurvObs_def]; simp

/-- The survival observable `contactSurvObs` equals $1$ on every nonempty configuration. -/
theorem contactSurvObs_of_nonempty {ξ : Finset V} (hξ : ξ.Nonempty) : contactSurvObs ξ = 1 := by
  rw [contactSurvObs_def]; simp [hξ]

/-- Nonnegativity $0 \le \mathbf{1}_{\mathrm{surv}}(\xi)$ of `contactSurvObs`. -/
theorem contactSurvObs_nonneg (ξ : Finset V) : 0 ≤ contactSurvObs ξ := by
  rw [contactSurvObs_def]; split_ifs <;> norm_num

/-- Upper bound $\mathbf{1}_{\mathrm{surv}}(\xi) \le 1$ for `contactSurvObs`. -/
theorem contactSurvObs_le_one (ξ : Finset V) : contactSurvObs ξ ≤ 1 := by
  rw [contactSurvObs_def]; split_ifs <;> norm_num

/-- Inclusion monotonicity of `contactSurvObs`. -/
theorem contactSurvObs_mono : Monotone (contactSurvObs (V := V)) := fun ξ₁ ξ₂ h₁₂ ↦ by
  by_cases h : ξ₁.Nonempty
  · rw [contactSurvObs_of_nonempty h, contactSurvObs_of_nonempty (h.mono h₁₂)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, contactSurvObs_empty]; exact contactSurvObs_nonneg ξ₂

/-- Two-site co-infection observable $\mathbf{1}_{\{\{u, v\} \subseteq \eta\}}$. -/
def bothInfectedObs (u v : V) (η : Finset V) : ℝ := by
  classical exact if u ∈ η ∧ v ∈ η then 1 else 0

/-- Definitional expansion of `bothInfectedObs` under `[DecidableEq V]`. -/
theorem bothInfectedObs_def [DecidableEq V] (u v : V) (η : Finset V) :
    bothInfectedObs u v η = if u ∈ η ∧ v ∈ η then 1 else 0 := by classical simp [bothInfectedObs]

/-- `bothInfectedObs u v η` equals $1$ if and only if both $u$ and $v$ lie in $\eta$. -/
theorem bothInfectedObs_eq_one_iff {u v : V} {η : Finset V} :
    bothInfectedObs u v η = 1 ↔ u ∈ η ∧ v ∈ η := by classical simp [bothInfectedObs]

/-- `bothInfectedObs u v η` equals $0$ if and only if not both $u$ and $v$ lie in $\eta$. -/
theorem bothInfectedObs_eq_zero_iff {u v : V} {η : Finset V} :
    bothInfectedObs u v η = 0 ↔ ¬ (u ∈ η ∧ v ∈ η) := by classical simp [bothInfectedObs]

/-- `bothInfectedObs u v` vanishes on $\emptyset$. -/
@[simp, grind =] theorem bothInfectedObs_empty (u v : V) :
    bothInfectedObs u v (∅ : Finset V) = 0 := by rw [bothInfectedObs_eq_zero_iff]; simp

/-- Identification of `bothInfectedObs u v` with `Set.indicator {η | u ∈ η ∧ v ∈ η} 1`. -/
theorem bothInfectedObs_eq_indicator (u v : V) :
    bothInfectedObs u v = Set.indicator {η : Finset V | u ∈ η ∧ v ∈ η} 1 := by
  ext η; by_cases h : u ∈ η ∧ v ∈ η <;> [rw [bothInfectedObs_eq_one_iff.mpr h, Set.indicator_of_mem
    (show η ∈ {η | u ∈ η ∧ v ∈ η} from h), Pi.one_apply]; rw [bothInfectedObs_eq_zero_iff.mpr h,
    Set.indicator_of_notMem (show η ∉ {η | u ∈ η ∧ v ∈ η} from h)]]

/-- Inclusion monotonicity of `bothInfectedObs u v`. -/
theorem bothInfectedObs_mono (u v : V) : Monotone (bothInfectedObs u v) := fun η₁ η₂ h₁₂ ↦ by
  by_cases h : u ∈ η₁ ∧ v ∈ η₁
  · rw [bothInfectedObs_eq_one_iff.mpr h, bothInfectedObs_eq_one_iff.mpr ⟨h₁₂ h.1, h₁₂ h.2⟩]
  · rw [bothInfectedObs_eq_zero_iff.mpr h]
    classical dsimp only [bothInfectedObs]; split_ifs <;> norm_num
end ElementaryJumps

section DuhamelHelpers
variable {S : Type*} [Fintype S]
private theorem hasDerivAt_jumpSemigroup_sub_apply (q : S → S → ℝ) {u u' : ℝ → S → ℝ} (t : ℝ)
    {s : ℝ} (hu : ∀ y : S, HasDerivAt (fun r ↦ u r y) (u' s y) s) (x : S) :
    HasDerivAt (fun r ↦ jumpSemigroup q (t - r) (u r) x)
      (jumpSemigroup q (t - s) (u' s - jumpGenerator q (u s)) x) s := by
  have hT : HasDerivAt (fun r ↦ jumpSemigroup q (t - r))
      (-((jumpGeneratorCLM q).comp (jumpSemigroup q (t - s)))) s := by
    simpa only [Function.comp_def, zero_sub, neg_one_smul] using (hasDerivAt_jumpSemigroup_clm q
      (t - s)).scomp s ((hasDerivAt_const s t).sub (hasDerivAt_id s))
  refine ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) x).hasFDerivAt.comp_hasDerivAt s
    (hT.clm_apply (hasDerivAt_pi.mpr hu))).congr_deriv ?_
  rw [jumpGeneratorCLM_comp_jumpSemigroup]; simp [sub_eq_add_neg, add_comm]

private theorem eq_jumpSemigroup_of_hasDerivAt_eq (q : S → S → ℝ) {u u' : ℝ → S → ℝ}
    (hu : ∀ (s : ℝ) (y : S), HasDerivAt (fun r ↦ u r y) (u' s y) s)
    (heq : ∀ (s : ℝ) (y : S), u' s y = jumpGenerator q (u s) y) (t : ℝ) (x : S) :
    u t x = jumpSemigroup q t (u 0) x := by
  have hd (s : ℝ) : HasDerivAt (fun r ↦ jumpSemigroup q (t - r) (u r) x) 0 s := by
    refine (hasDerivAt_jumpSemigroup_sub_apply q t (hu s) x).congr_deriv ?_
    rw [show u' s - jumpGenerator q (u s) = 0 by ext y; simp [heq s y], map_zero, Pi.zero_apply]
  simpa [jumpSemigroup_zero_apply] using
    is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

private theorem le_jumpSemigroup_of_hasDerivAt_le {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    {u u' : ℝ → S → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ (s : ℝ) (y : S), HasDerivAt (fun r ↦ u r y) (u' s y) s)
    (hle : ∀ s ∈ Set.Icc 0 t, ∀ y : S, u' s y ≤ jumpGenerator q (u s) y) (x : S) :
    u t x ≤ jumpSemigroup q t (u 0) x := by
  let Φ : ℝ → ℝ := fun r ↦ jumpSemigroup q (t - r) (u r) x
  have hΦ (s : ℝ) : HasDerivAt Φ (jumpSemigroup q (t - s) (u' s - jumpGenerator q (u s)) x) s :=
    hasDerivAt_jumpSemigroup_sub_apply q t (hu s) x
  have hanti : AntitoneOn Φ (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (continuous_iff_continuousAt.mpr fun s ↦ (hΦ s).continuousAt).continuousOn
      (Differentiable.differentiableOn fun s ↦ (hΦ s).differentiableAt) fun s hs ↦ ?_
    have hs' : s ∈ Set.Icc 0 t := interior_subset hs; have hnn := jumpSemigroup_nonneg hq
      (sub_nonneg.mpr hs'.2) (f := jumpGenerator q (u s) - u' s)
      (fun y ↦ sub_nonneg.mpr (hle s hs' y)) x
    rw [(hΦ s).deriv, map_sub, Pi.sub_apply]; rw [map_sub, Pi.sub_apply] at hnn; linarith
  simpa [Φ, jumpSemigroup_zero_apply] using hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht

private theorem hasDerivAt_exp_const_mul (c s : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (c * r)) (c * Real.exp (c * s)) s := by
  simpa only [mul_one, mul_comm] using ((hasDerivAt_id' s).const_mul c).exp

private theorem sum_eq_sum_blocks {α ι : Type*} [Fintype α] [Fintype ι]
    (A : ι → Set α) [∀ i, Fintype (A i)] (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (Φ : α → ℝ) (h0 : ∀ x : α, (∀ i, x ∉ A i) → Φ x = 0) :
    ∑ x : α, Φ x = ∑ i : ι, ∑ y : A i, Φ y.val := by
  classical
  let S (i : ι) : Finset α := Finset.univ.map (Function.Embedding.subtype (· ∈ A i))
  have hp : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) S := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun x hxi hxj ↦ by
      rcases Finset.mem_map.mp hxi, Finset.mem_map.mp hxj with ⟨⟨⟨a, hi⟩, -, rfl⟩, ⟨b, hj⟩, -, heq⟩
      exact Set.disjoint_left.mp (hdisj hij) hi ((show b = a from heq) ▸ hj)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.biUnion S)) fun x _ hx ↦ h0 x fun i hi ↦
    hx (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_map.mpr ⟨⟨x, hi⟩,
      Finset.mem_univ _, rfl⟩⟩), Finset.sum_biUnion hp]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_map _ _ _
end DuhamelHelpers

section ContactOperators
variable {V : Type*} [Fintype V]
/-- Off-diagonal contact jump rate kernel $q^{\mathrm{cp}}_{G, \lambda}(\xi, \eta)$. -/
def contactJumpRate (G : SimpleGraph V) (rate : ℝ) (ξ η : Finset V) : ℝ := by
  classical exact if ξ = η then 0 else
    (∑ u : V, if contactRecoveryJump u ξ = η then (1 : ℝ) else 0) + max rate 0 *
      ∑ u : V, ∑ v : V, if G.Adj u v ∧ contactArrowJump G u v ξ = η then (1 : ℝ) else 0

/-- Definitional expansion of `contactJumpRate` under decidable equality and adjacency. -/
theorem contactJumpRate_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (rate : ℝ)
    (ξ η : Finset V) : contactJumpRate G rate ξ η = if ξ = η then 0 else
      (∑ u : V, if contactRecoveryJump u ξ = η then (1 : ℝ) else 0) + max rate 0 *
        ∑ u : V, ∑ v : V, if G.Adj u v ∧ contactArrowJump G u v ξ = η then (1 : ℝ) else 0 := by
  classical dsimp only [contactJumpRate]; split_ifs
  · rfl
  · exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl) (congrArg _ <|
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl)

/-- Diagonal contact jump rates vanish: $q^{\mathrm{cp}}_{G, \lambda}(\xi, \xi) = 0$. -/
@[simp, grind =] theorem contactJumpRate_diag (G : SimpleGraph V) (rate : ℝ) (ξ : Finset V) :
    contactJumpRate G rate ξ ξ = 0 := by classical simp [contactJumpRate]

/-- Nonnegativity of the jump rate kernel $q^{\mathrm{cp}}_{G, \lambda}(\xi, \eta) \ge 0$. -/
theorem contactJumpRate_nonneg (G : SimpleGraph V) (rate : ℝ) (ξ η : Finset V) :
    0 ≤ contactJumpRate G rate ξ η := by
  classical
  rw [contactJumpRate_def]; split_ifs <;> [exact le_rfl; exact add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (mul_nonneg (le_max_right rate 0) <|
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)]

/-- Off-diagonal nonnegativity `HasNonnegOffDiag (contactJumpRate G rate)`. -/
theorem hasNonnegOffDiag_contactJumpRate (G : SimpleGraph V) (rate : ℝ) :
    HasNonnegOffDiag (contactJumpRate G rate) :=
  hasNonnegOffDiag_of_nonneg (contactJumpRate_nonneg G rate)

private theorem subset_or_subset_of_contactJumpRate_ne_zero {G : SimpleGraph V} {rate : ℝ}
    {ξ η : Finset V} (h : contactJumpRate G rate ξ η ≠ 0) : η ⊆ ξ ∨ ξ ⊆ η := by
  classical
  by_contra hnot; push Not at hnot; obtain ⟨h₁, h₂⟩ := hnot; apply h
  rw [contactJumpRate_def]; split_ifs
  · rfl
  · simp [show ∀ u, contactRecoveryJump u ξ ≠ η from fun u hu ↦ h₁ (hu ▸
      contactRecoveryJump_subset u ξ), show ∀ u v, ¬ (G.Adj u v ∧ contactArrowJump G u v ξ = η) from
      fun u v ⟨_, huv⟩ ↦ h₂ (huv ▸ subset_contactArrowJump G u v ξ)]

/-- Finite-graph contact generator $\mathcal{L}_{G, \lambda} f$ on `Finset V → ℝ`. -/
def contactGenerator (G : SimpleGraph V) (rate : ℝ) (f : Finset V → ℝ) : Finset V → ℝ :=
  jumpGenerator (contactJumpRate G rate) f

/-- Definitional expansion of `contactGenerator` via `jumpGenerator`. -/
theorem contactGenerator_def (G : SimpleGraph V) (rate : ℝ) (f : Finset V → ℝ) :
    contactGenerator G rate f = jumpGenerator (contactJumpRate G rate) f := rfl

private theorem contactGenerator_eq_sum (G : SimpleGraph V) (rate : ℝ) (f : Finset V → ℝ)
    (ξ : Finset V) : contactGenerator G rate f ξ = (∑ u : V, (f (contactRecoveryJump u ξ) - f ξ)) +
      max rate 0 * ∑ u : V, ∑ v : V, (f (contactArrowJump G u v ξ) - f ξ) := by
  classical
  rw [contactGenerator_def, jumpGenerator_apply]
  have hterm (η : Finset V) : contactJumpRate G rate ξ η * (f η - f ξ) =
      (∑ u : V, if contactRecoveryJump u ξ = η then f η - f ξ else 0) + max rate 0 *
        ∑ u : V, ∑ v : V, if G.Adj u v ∧ contactArrowJump G u v ξ = η then f η - f ξ else 0 := by
    by_cases hξη : ξ = η
    · subst hξη; simp
    · rw [contactJumpRate_def]; simp only [hξη, ↓reduceIte]; rw [add_mul, mul_assoc, Finset.sum_mul,
        Finset.sum_mul]; refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring)
          (congrArg _ <| Finset.sum_congr rfl fun _ _ ↦ ?_)
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  simp_rw [hterm]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  · congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hadj : G.Adj u v <;> [simp [hadj]; simp [hadj, contactArrowJump_of_not_adj hadj]]

/-- Generator decomposition of $\mathcal{L}_{G, \lambda} f(\xi)$ via elementary jumps. -/
theorem contactGenerator_apply (G : SimpleGraph V) (rate : ℝ) (f : Finset V → ℝ) (ξ : Finset V) :
    contactGenerator G rate f ξ = (∑ u : V, (f (contactRecoveryJump u ξ) - f ξ)) +
      max rate 0 * ∑ u : V, ∑ v : V, Set.indicator {p : V × V | G.Adj p.1 p.2}
        (fun p ↦ f (contactArrowJump G p.1 p.2 ξ) - f ξ) (u, v) := by
  rw [contactGenerator_eq_sum]; congr 2
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_; by_cases hadj : G.Adj u v
  · exact (Set.indicator_of_mem (show (u, v) ∈ {p : V × V | G.Adj p.1 p.2} from hadj)
      (fun p : V × V ↦ f (contactArrowJump G p.1 p.2 ξ) - f ξ)).symm
  · rw [Set.indicator_of_notMem (show (u, v) ∉ {p : V × V | G.Adj p.1 p.2} from hadj),
      contactArrowJump_of_not_adj hadj, sub_self]

/-- The empty configuration $\emptyset$ is an absorbing state for `contactGenerator`. -/
@[simp] theorem contactGenerator_empty (G : SimpleGraph V) (rate : ℝ) (f : Finset V → ℝ) :
    contactGenerator G rate f ∅ = 0 := by rw [contactGenerator_eq_sum]; simp

/-- Finite-graph contact semigroup $P_t^{G, \lambda} f = \exp(t \mathcal{L}_{G, \lambda}) f$. -/
def contactSemigroup (G : SimpleGraph V) (rate t : ℝ) (f : Finset V → ℝ) : Finset V → ℝ :=
  jumpSemigroup (contactJumpRate G rate) t f

/-- Definitional expansion of `contactSemigroup` via `jumpSemigroup`. -/
theorem contactSemigroup_def (G : SimpleGraph V) (rate t : ℝ) (f : Finset V → ℝ) :
    contactSemigroup G rate t f = jumpSemigroup (contactJumpRate G rate) t f := rfl

/-- At time $0$, `contactSemigroup` acts as the identity. -/
@[simp] theorem contactSemigroup_zero (G : SimpleGraph V) (rate : ℝ) (f : Finset V → ℝ) :
    contactSemigroup G rate 0 f = f := jumpSemigroup_zero_apply (contactJumpRate G rate) f

/-- Semigroup composition law $P_{s + t}^{G, \lambda} f = P_s^{G, \lambda}(P_t^{G, \lambda} f)$. -/
theorem contactSemigroup_add (G : SimpleGraph V) (rate s t : ℝ) (f : Finset V → ℝ) :
    contactSemigroup G rate (s + t) f = contactSemigroup G rate s (contactSemigroup G rate t f) :=
  jumpSemigroup_apply_add (contactJumpRate G rate) s t f

/-- `contactSemigroup` fixes constant observables at all times $t \in \mathbb{R}$. -/
@[simp] theorem contactSemigroup_const (G : SimpleGraph V) (rate t c : ℝ) :
    contactSemigroup G rate t (fun _ ↦ c) = fun _ ↦ c :=
  jumpSemigroup_const (contactJumpRate G rate) t c

/-- Pointwise Kolmogorov forward derivative of $t \mapsto (P_t^{G, \lambda} f)(\xi)$. -/
theorem hasDerivAt_contactSemigroup (G : SimpleGraph V) (rate : ℝ) (f : Finset V → ℝ)
    (ξ : Finset V) (t₀ : ℝ) : HasDerivAt (fun t ↦ contactSemigroup G rate t f ξ)
      (contactGenerator G rate (contactSemigroup G rate t₀ f) ξ) t₀ :=
  hasDerivAt_jumpSemigroup (contactJumpRate G rate) f ξ t₀

/-- Absorbing empty state: $(P_t^{G, \lambda} f)(\emptyset) = f(\emptyset)$ for all $t$. -/
@[simp] theorem contactSemigroup_empty (G : SimpleGraph V) (rate t : ℝ) (f : Finset V → ℝ) :
    contactSemigroup G rate t f ∅ = f ∅ := by
  have hd (s : ℝ) : HasDerivAt (fun r ↦ contactSemigroup G rate r f ∅) 0 s := by
    simpa [contactGenerator_empty] using hasDerivAt_contactSemigroup G rate f ∅ s
  simpa using is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Positivity preservation: for $t \ge 0$, `contactSemigroup` maps nonnegative observables to
nonnegative observables. -/
theorem contactSemigroup_nonneg (G : SimpleGraph V) (rate : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {f : Finset V → ℝ} (hf : ∀ η, 0 ≤ f η) (ξ : Finset V) : 0 ≤ contactSemigroup G rate t f ξ :=
  jumpSemigroup_nonneg (hasNonnegOffDiag_contactJumpRate G rate) ht hf ξ

/-- Pointwise order preservation of `contactSemigroup` in the observable for $t \ge 0$. -/
theorem contactSemigroup_mono_fun (G : SimpleGraph V) (rate : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {f g : Finset V → ℝ} (hfg : ∀ η, f η ≤ g η) (ξ : Finset V) :
    contactSemigroup G rate t f ξ ≤ contactSemigroup G rate t g ξ :=
  jumpSemigroup_mono (hasNonnegOffDiag_contactJumpRate G rate) ht hfg ξ

/-- Generator coalescing self-duality for `contactGenerator` and `coalescingHitting`. -/
theorem contactGenerator_coalescingHitting_comm (G : SimpleGraph V) (rate : ℝ) (ξ η : Finset V) :
    contactGenerator G rate (fun ξ' ↦ coalescingHitting ξ' η) ξ =
      contactGenerator G rate (coalescingHitting ξ) η := by
  rw [contactGenerator_eq_sum, contactGenerator_eq_sum]; congr 1
  · exact Finset.sum_congr rfl fun u _ ↦ by rw [coalescingHitting_contactRecoveryJump u ξ η]
  · congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl
      fun u _ ↦ by rw [coalescingHitting_contactArrowJump G u v ξ η]

/-- Semigroup coalescing self-duality for `contactSemigroup` and `coalescingHitting` at all $t$. -/
theorem contactSemigroup_coalescingHitting_comm (G : SimpleGraph V) (rate t : ℝ) (ξ η : Finset V) :
    contactSemigroup G rate t (fun ξ' ↦ coalescingHitting ξ' η) ξ =
      contactSemigroup G rate t (coalescingHitting ξ) η := by
  symm; let q := contactJumpRate G rate; have h := eq_jumpSemigroup_of_hasDerivAt_eq q
    (u := fun s ξ' ↦ jumpSemigroup q s (coalescingHitting ξ') η)
    (u' := fun s ξ' ↦ jumpSemigroup q s (jumpGenerator q (coalescingHitting ξ')) η)
    (fun s ξ' ↦ hasDerivAt_jumpSemigroup_backward q (coalescingHitting ξ') η s) (fun _ ξ' ↦ ?_) t ξ
  · simpa [q, contactSemigroup_def] using h
  · have hdual : jumpGenerator q (coalescingHitting ξ') =
        ∑ ζ : Finset V, q ξ' ζ • (coalescingHitting ζ - coalescingHitting ξ') := by
      ext η'; rw [← contactGenerator_def, ← contactGenerator_coalescingHitting_comm,
        contactGenerator_def]; simp [q, jumpGenerator_apply]
    rw [hdual, map_sum, Finset.sum_apply, jumpGenerator_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp

private theorem totalJumpBound_le_unifClockRate (G : SimpleGraph V) [DecidableRel G.Adj]
    (rate : ℝ) : (Fintype.card V : ℝ) +
      max rate 0 * (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0) ≤
      unifClockRate (contactJumpRate G rate) := by
  classical
  let q := contactJumpRate G rate
  have hsing (u : V) : 1 + max rate 0 * (∑ v : V, if G.Adj u v then (1 : ℝ) else 0) ≤
      ∑ η : Finset V, |q {u} η| := by
    have hrow : contactGenerator G rate (fun η ↦ if η = {u} then 0 else 1) {u} =
        ∑ η : Finset V, |q {u} η| := by
      rw [contactGenerator_def, jumpGenerator_apply]; refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [abs_of_nonneg (contactJumpRate_nonneg G rate {u} η)]
      by_cases h : η = {u} <;> [(subst h; simp); simp [h]]
    rw [← hrow, contactGenerator_eq_sum]; simp only [↓reduceIte, sub_zero]
    have hne : contactRecoveryJump u ({u} : Finset V) ≠ {u} := fun heq ↦
      (mem_contactRecoveryJump.mp (heq ▸ Finset.mem_singleton_self u)).2 rfl
    have hrec : (1 : ℝ) ≤ ∑ w : V, (if contactRecoveryJump w {u} = {u} then (0 : ℝ) else 1) := by
      simpa [hne] using Finset.single_le_sum
        (f := fun w : V ↦ if contactRecoveryJump w {u} = {u} then (0 : ℝ) else 1)
        (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ u)
    have harr : (∑ v : V, if G.Adj u v then (1 : ℝ) else 0) ≤
        ∑ a : V, ∑ v : V, (if contactArrowJump G a v {u} = {u} then (0 : ℝ) else 1) :=
      (Finset.sum_le_sum fun v _ ↦ by
        split_ifs with hadj heq <;> [exact (hadj.ne (Finset.mem_singleton.mp (heq ▸
          mem_contactArrowJump.mpr (Or.inr ⟨rfl, Finset.mem_singleton_self u, hadj⟩))).symm).elim;
          exact le_rfl; exact le_rfl; norm_num]).trans <| Finset.single_le_sum
        (f := fun a : V ↦ ∑ v : V, if contactArrowJump G a v {u} = {u} then (0 : ℝ) else 1)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ u)
    linarith [mul_le_mul_of_nonneg_left harr (le_max_right rate 0)]
  have hsum_u := Finset.sum_le_sum (s := Finset.univ) fun u _ ↦ hsing u
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_u
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum_u
  have himg : ∑ u : V, ∑ η : Finset V, |q {u} η| ≤ ∑ ξ : Finset V, ∑ η : Finset V, |q ξ η| := by
    rw [← Finset.sum_image (f := fun ξ : Finset V ↦ ∑ η : Finset V, |q ξ η|)
      (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [unifClockRate_def]; linarith

private theorem unifStepCLM_contactJumpRate_eq (G : SimpleGraph V) [DecidableRel G.Adj] (rate : ℝ)
    (f : Finset V → ℝ) (ξ : Finset V) :
    let q := contactJumpRate G rate; let Λ := unifClockRate q
    let C := (Fintype.card V : ℝ) + max rate 0 * ∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0
    (0 ≤ 1 - Λ⁻¹ * C) ∧ unifStepCLM q f ξ = (1 - Λ⁻¹ * C) * f ξ +
      Λ⁻¹ * (∑ u : V, f (contactRecoveryJump u ξ)) + Λ⁻¹ * max rate 0 *
        ∑ u : V, ∑ v : V, if G.Adj u v then f (contactArrowJump G u v ξ) else 0 := by
  intro q Λ C; refine ⟨by rw [sub_nonneg, inv_mul_eq_div, div_le_one (unifClockRate_pos q)]; exact
    totalJumpBound_le_unifClockRate G rate, ?_⟩
  have hgen : jumpGenerator q f ξ =
      (∑ u : V, f (contactRecoveryJump u ξ)) - (Fintype.card V : ℝ) * f ξ +
        max rate 0 * ((∑ u : V, ∑ v : V, if G.Adj u v then f (contactArrowJump G u v ξ) else 0) -
          (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0) * f ξ) := by
    change contactGenerator G rate f ξ = _; rw [contactGenerator_eq_sum]; congr 1
    · simp [Finset.sum_sub_distrib]
    · congr 1; have hind (u v : V) : f (contactArrowJump G u v ξ) - f ξ =
          (if G.Adj u v then f (contactArrowJump G u v ξ) else 0) -
          (if G.Adj u v then (1 : ℝ) else 0) * f ξ := by
        split_ifs with hadj <;> [ring; simp [contactArrowJump_of_not_adj hadj]]
      simp_rw [hind, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [unifStepCLM_apply, hgen]; dsimp only [C]; ring

private theorem contactSemigroup_closed_cone {G : SimpleGraph V} {rate t : ℝ}
    {P : (Finset V → ℝ) → Prop} (hzero : P 0) (hadd : ∀ {g₁ g₂}, P g₁ → P g₂ → P (g₁ + g₂))
    (hsmul : ∀ {c : ℝ} {g}, 0 ≤ c → P g → P (c • g))
    (hrec : ∀ {g} (u : V), P g → P fun ξ ↦ g (contactRecoveryJump u ξ))
    (harr : ∀ {g} (u v : V), P g → P fun ξ ↦ g (contactArrowJump G u v ξ))
    (hlim : ∀ {s : ℕ → Finset V → ℝ} {g}, (∀ n, P (s n)) →
      (∀ ξ, HasSum (fun n ↦ s n ξ) (g ξ)) → P g)
    {f : Finset V → ℝ} (hf : P f) (ht : 0 ≤ t) : P (contactSemigroup G rate t f) := by
  classical
  let q := contactJumpRate G rate; let Λ := unifClockRate q
  let C := (Fintype.card V : ℝ) + max rate 0 * ∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0
  have hΛpos : 0 < Λ := unifClockRate_pos q; have hdiag : 0 ≤ 1 - Λ⁻¹ * C :=
    (unifStepCLM_contactJumpRate_eq G rate f ∅).1
  have hstep {g : Finset V → ℝ} (hg : P g) : P (unifStepCLM q g) := by
    have heq : (unifStepCLM q g : Finset V → ℝ) = (1 - Λ⁻¹ * C) • g +
        Λ⁻¹ • (∑ u : V, fun ξ ↦ g (contactRecoveryJump u ξ)) + (Λ⁻¹ * max rate 0) • ∑ u : V,
          ∑ v : V, if G.Adj u v then fun ξ ↦ g (contactArrowJump G u v ξ) else 0 := by
      ext ξ; rw [(unifStepCLM_contactJumpRate_eq G rate g ξ).2]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]; congr 2
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
    rw [heq]; refine hadd (hadd (hsmul hdiag hg) (hsmul (inv_nonneg.mpr hΛpos.le)
      (Finset.sum_induction _ P (fun _ _ ↦ hadd) hzero fun u _ ↦ hrec u hg)))
      (hsmul (mul_nonneg (inv_nonneg.mpr hΛpos.le) (le_max_right rate 0))
        (Finset.sum_induction _ P (fun _ _ ↦ hadd) hzero fun u _ ↦
          Finset.sum_induction _ P (fun _ _ ↦ hadd) hzero fun v _ ↦ ?_))
    split_ifs <;> [exact harr u v hg; exact hzero]
  have hpow (n : ℕ) : P ((unifStepCLM q ^ n) f) :=
    Nat.rec hf (fun _ ih ↦ by rw [pow_succ', mul_apply_eq_comp]; exact hstep ih) n
  exact hlim (fun n ↦ hsmul (mul_nonneg (Real.exp_nonneg _)
    (div_nonneg (pow_nonneg (mul_nonneg hΛpos.le ht) n) (Nat.cast_nonneg _))) (hpow n))
    (fun ξ ↦ hasSum_jumpSemigroup_unif q t f ξ)

/-- Attractiveness: for $t \ge 0$, `contactSemigroup` preserves inclusion-monotonicity. -/
theorem _root_.Monotone.contactSemigroup {G : SimpleGraph V} {rate t : ℝ} {f : Finset V → ℝ}
    (hf : Monotone f) (ht : 0 ≤ t) : Monotone (ProbabilityTheory.contactSemigroup G rate t f) :=
  contactSemigroup_closed_cone (P := Monotone) monotone_const (fun h₁ h₂ ↦ h₁.add h₂)
    (fun hc hg ↦ hg.const_mul hc) (fun u hg ↦ hg.comp (contactRecoveryJump_mono u))
    (fun u v hg ↦ hg.comp (contactArrowJump_mono G u v)) (fun hs hsum _ _ h₁₂ ↦ sub_nonneg.mp <|
      ((hsum _).sub (hsum _)).nonneg fun n ↦ sub_nonneg.mpr (hs n h₁₂)) hf ht

/-- Preservation of union subadditivity under `contactSemigroup` at nonnegative times $t \ge 0$. -/
theorem contactSemigroup_union_le [DecidableEq V] (G : SimpleGraph V) (rate : ℝ)
    {f : Finset V → ℝ} (hf : ∀ ξ₁ ξ₂ : Finset V, f (ξ₁ ∪ ξ₂) ≤ f ξ₁ + f ξ₂) {t : ℝ} (ht : 0 ≤ t)
    (ξ₁ ξ₂ : Finset V) : contactSemigroup G rate t f (ξ₁ ∪ ξ₂) ≤
      contactSemigroup G rate t f ξ₁ + contactSemigroup G rate t f ξ₂ :=
  contactSemigroup_closed_cone (P := fun g ↦ ∀ η₁ η₂, g (η₁ ∪ η₂) ≤ g η₁ + g η₂)
    (fun _ _ ↦ by simp) (fun h₁ h₂ a b ↦ by simp only [Pi.add_apply]; linarith [h₁ a b, h₂ a b])
    (fun hc hg a b ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]; linarith [mul_le_mul_of_nonneg_left (hg a b) hc])
    (fun u hg η₁ η₂ ↦ by dsimp only; rw [contactRecoveryJump_union]; exact hg _ _)
    (fun u v hg η₁ η₂ ↦ by dsimp only; rw [contactArrowJump_union]; exact hg _ _)
    (fun hs hsum η₁ η₂ ↦ sub_nonneg.mp <| (((hsum η₁).add (hsum η₂)).sub
      (hsum (η₁ ∪ η₂))).nonneg fun n ↦ sub_nonneg.mpr (hs n η₁ η₂)) hf ht ξ₁ ξ₂

/-- Subgraph and rate monotonicity of `contactSemigroup` on monotone observables for $t \ge 0$. -/
theorem contactSemigroup_le_of_le {G₁ G₂ : SimpleGraph V} {rate₁ rate₂ t : ℝ} {f : Finset V → ℝ}
    (hf : Monotone f) (hG : G₁ ≤ G₂) (hrate : rate₁ ≤ rate₂) (ht : 0 ≤ t) (ξ : Finset V) :
    contactSemigroup G₁ rate₁ t f ξ ≤ contactSemigroup G₂ rate₂ t f ξ := by
  have h := le_jumpSemigroup_of_hasDerivAt_le (hasNonnegOffDiag_contactJumpRate G₂ rate₂) ht
    (u := fun s ↦ contactSemigroup G₁ rate₁ s f)
    (u' := fun s ↦ contactGenerator G₁ rate₁ (contactSemigroup G₁ rate₁ s f))
    (fun s η ↦ hasDerivAt_contactSemigroup G₁ rate₁ f η s) (fun s hs η ↦ ?_) ξ
  · simpa [contactSemigroup_def] using h
  · have hmono : Monotone (contactSemigroup G₁ rate₁ s f) := hf.contactSemigroup hs.1
    rw [← contactGenerator_def, contactGenerator_eq_sum, contactGenerator_eq_sum]
    refine add_le_add le_rfl (mul_le_mul (max_le_max_right 0 hrate) ?_ ?_ (le_max_right rate₂ 0))
    · refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ sub_le_sub_right (hmono ?_) _
      intro x hx; rw [mem_contactArrowJump] at hx ⊢
      exact hx.imp id fun ⟨hx', hu, hadj⟩ ↦ ⟨hx', hu, hG hadj⟩
    · exact Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
        sub_nonneg.mpr (hmono (subset_contactArrowJump G₁ u v η))

/-- Dynamic **Harris--FKG positive association**: for inclusion-monotone $f, g$ and $t \ge 0$,
$(P_t^{G, \lambda} f)(\xi)\,(P_t^{G, \lambda} g)(\xi) \le (P_t^{G, \lambda}(f g))(\xi)$. -/
theorem contactSemigroup_mul_ge_of_monotone {G : SimpleGraph V} {rate t : ℝ} {f g : Finset V → ℝ}
    (hf : Monotone f) (hg : Monotone g) (ht : 0 ≤ t) (ξ : Finset V) :
    contactSemigroup G rate t f ξ * contactSemigroup G rate t g ξ ≤
      contactSemigroup G rate t (fun η ↦ f η * g η) ξ := by
  let q := contactJumpRate G rate; let fs (s : ℝ) := contactSemigroup G rate s f
  let gs (s : ℝ) := contactSemigroup G rate s g
  have h := le_jumpSemigroup_of_hasDerivAt_le (hasNonnegOffDiag_contactJumpRate G rate) ht
    (u := fun s η ↦ fs s η * gs s η) (u' := fun s η ↦ contactGenerator G rate (fs s) η * gs s η +
      fs s η * contactGenerator G rate (gs s) η)
    (fun s η ↦ (hasDerivAt_contactSemigroup G rate f η s).mul
      (hasDerivAt_contactSemigroup G rate g η s)) (fun s hs η ↦ ?_) ξ
  · simpa [fs, gs, q, contactSemigroup_def] using h
  · have hfs : Monotone (fs s) := hf.contactSemigroup hs.1
    have hgs : Monotone (gs s) := hg.contactSemigroup hs.1
    have hcarr : jumpGenerator q (fun ζ ↦ fs s ζ * gs s ζ) η -
        (contactGenerator G rate (fs s) η * gs s η + fs s η * contactGenerator G rate (gs s) η) =
        ∑ ζ : Finset V, q η ζ * ((fs s ζ - fs s η) * (gs s ζ - gs s η)) := by
      rw [contactGenerator_def, contactGenerator_def, jumpGenerator_apply, jumpGenerator_apply,
        jumpGenerator_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hnn : 0 ≤ ∑ ζ : Finset V, q η ζ * ((fs s ζ - fs s η) * (gs s ζ - gs s η)) :=
      Finset.sum_nonneg fun ζ _ ↦ by
        by_cases hq0 : q η ζ = 0
        · simp [hq0]
        · refine mul_nonneg (contactJumpRate_nonneg G rate η ζ) ?_
          rcases subset_or_subset_of_contactJumpRate_ne_zero hq0 with hsub | hsup <;>
            [exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hfs hsub))
              (sub_nonpos.mpr (hgs hsub));
             exact mul_nonneg (sub_nonneg.mpr (hfs hsup)) (sub_nonneg.mpr (hgs hsup))]
    linarith

/-- Nonnegativity of finite-graph contact survival probability at $t \ge 0$. -/
theorem contactSemigroup_contactSurvObs_nonneg (G : SimpleGraph V) (rate : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (ξ : Finset V) : 0 ≤ contactSemigroup G rate t contactSurvObs ξ :=
  contactSemigroup_nonneg G rate ht contactSurvObs_nonneg ξ

/-- Upper bound $(P_t^{G, \lambda} \mathbf{1}_{\mathrm{surv}})(\xi) \le 1$ at $t \ge 0$. -/
theorem contactSemigroup_contactSurvObs_le_one (G : SimpleGraph V) (rate : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (ξ : Finset V) : contactSemigroup G rate t contactSurvObs ξ ≤ 1 := by
  simpa using contactSemigroup_mono_fun G rate ht contactSurvObs_le_one ξ

private theorem contactSemigroup_contactSurvObs_le_self (G : SimpleGraph V) (rate : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (ξ : Finset V) :
    contactSemigroup G rate t contactSurvObs ξ ≤ contactSurvObs ξ := by
  by_cases hξ : ξ.Nonempty
  · rw [contactSurvObs_of_nonempty hξ]; exact contactSemigroup_contactSurvObs_le_one G rate ht ξ
  · rw [Finset.not_nonempty_iff_eq_empty.mp hξ, contactSemigroup_empty]

/-- Time-antitonicity of finite-graph survival probability on $[0, \infty)$. -/
theorem contactSemigroup_contactSurvObs_anti (G : SimpleGraph V) (rate : ℝ) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ξ : Finset V) :
    contactSemigroup G rate t₂ contactSurvObs ξ ≤ contactSemigroup G rate t₁ contactSurvObs ξ := by
  rw [show t₂ = t₁ + (t₂ - t₁) by ring, contactSemigroup_add]
  exact contactSemigroup_mono_fun G rate ht₁
    (contactSemigroup_contactSurvObs_le_self G rate (sub_nonneg.mpr ht₁₂)) ξ

private theorem le_contactSemigroup_of_edge_subsol [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) {rate h : ℝ} (hrate : 0 ≤ rate) (hh : 0 ≤ h) {f : Finset V → ℝ}
    (hf : Monotone f) {c₁₁ c₁₀ c₀₁ c₁₁' c₁₀' c₀₁' : ℝ → ℝ}
    (hd₁₁ : ∀ s, HasDerivAt c₁₁ (c₁₁' s) s) (hd₁₀ : ∀ s, HasDerivAt c₁₀ (c₁₀' s) s)
    (hd₀₁ : ∀ s, HasDerivAt c₀₁ (c₀₁' s) s)
    (h11 : ∀ s ∈ Set.Icc 0 h, c₁₁' s ≤ c₁₀ s + c₀₁ s - 2 * c₁₁ s)
    (h10 : ∀ s ∈ Set.Icc 0 h, c₁₀' s ≤ -c₁₀ s + rate * (c₁₁ s - c₁₀ s))
    (h01 : ∀ s ∈ Set.Icc 0 h, c₀₁' s ≤ -c₀₁ s + rate * (c₁₁ s - c₀₁ s)) (h0 : ∀ η : Finset V,
      (if u ∈ η then if v ∈ η then c₁₁ 0 else c₁₀ 0 else if v ∈ η then c₀₁ 0 else 0) = f η)
    (ξ : Finset V) : (if u ∈ ξ then if v ∈ ξ then c₁₁ h else c₁₀ h else if v ∈ ξ then c₀₁ h else 0)
      ≤ contactSemigroup G rate h f ξ := by
  have huv : u ≠ v := hadj.ne; let E : SimpleGraph V := SimpleGraph.fromRel fun x y ↦ x = u ∧ y = v
  have hEG : E ≤ G := fun _ _ hxy ↦ by
    rcases hxy.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hadj; exact hadj.symm]
  have hEuv : E.Adj u v := ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
  let Φ (τ : ℝ) (η : Finset V) :=
    if u ∈ η then if v ∈ η then c₁₁ τ else c₁₀ τ else if v ∈ η then c₀₁ τ else 0
  let Φ' (τ : ℝ) (η : Finset V) :=
    if u ∈ η then if v ∈ η then c₁₁' τ else c₁₀' τ else if v ∈ η then c₀₁' τ else 0
  have hderiv (s : ℝ) (η : Finset V) : HasDerivAt (fun r ↦ Φ r η) (Φ' s η) s := by
    dsimp only [Φ, Φ']; split_ifs <;>
      [exact hd₁₁ s; exact hd₁₀ s; exact hd₀₁ s; exact hasDerivAt_const s 0]
  refine le_trans ?_ (contactSemigroup_le_of_le hf hEG le_rfl hh ξ)
  have hsub := le_jumpSemigroup_of_hasDerivAt_le (hasNonnegOffDiag_contactJumpRate E rate) hh
    (u := Φ) (u' := Φ') hderiv (fun s hs η ↦ ?_) ξ
  · rw [show Φ 0 = f from funext h0, ← contactSemigroup_def] at hsub; exact hsub
  · rw [← contactGenerator_def, contactGenerator_eq_sum, max_eq_left hrate]
    have hrec : ∑ z : V, (Φ s (contactRecoveryJump z η) - Φ s η) =
        (Φ s (contactRecoveryJump u η) - Φ s η) + (Φ s (contactRecoveryJump v η) - Φ s η) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset V)), Finset.sum_pair huv]
      intro z _ hz; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      simp [Φ, show u ∈ contactRecoveryJump z η ↔ u ∈ η by simp [Ne.symm hz.1],
        show v ∈ contactRecoveryJump z η ↔ v ∈ η by simp [Ne.symm hz.2]]
    have harr : ∑ a : V, ∑ b : V, (Φ s (contactArrowJump E a b η) - Φ s η) =
        (Φ s (contactArrowJump E u v η) - Φ s η) + (Φ s (contactArrowJump E v u η) - Φ s η) := by
      rw [← Fintype.sum_prod_type fun p : V × V ↦ Φ s (contactArrowJump E p.1 p.2 η) - Φ s η,
        ← Finset.sum_subset (Finset.subset_univ ({(u, v), (v, u)} : Finset (V × V))),
        Finset.sum_pair (fun hp ↦ huv (Prod.mk.inj hp).1)]; rintro ⟨a, b⟩ _ hab
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hab
      have hna : ¬ E.Adj a b := fun ⟨_, h'⟩ ↦ h'.elim hab.1 fun h'' ↦ hab.2 ⟨h''.2, h''.1⟩
      rw [contactArrowJump_of_not_adj hna, sub_self]
    rw [hrec, harr]; by_cases hu : u ∈ η <;> by_cases hv : v ∈ η <;>
      simp only [Φ, Φ', hu, hv, huv, huv.symm, hEuv, hEuv.symm, mem_contactRecoveryJump,
        mem_contactArrowJump, ne_eq, not_true_eq_false, not_false_eq_true, and_self, and_false,
        and_true, or_self, or_true, or_false, ↓reduceIte] <;>
      [linarith [h11 s hs]; linarith [h10 s hs]; linarith [h01 s hs]; linarith]

/-- Single-edge transmission lower bound: when $u \sim_G v$, $\lambda \ge 0$, and $h \ge 0$,
$(P_h^{G, \lambda} H(\cdot, \{v\}))(\{u\}) \ge e^{-h}(1 - e^{-\lambda h})$. -/
theorem le_contactSemigroup_coalescingHitting_singleton {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) {rate : ℝ} (hrate : 0 ≤ rate) {h : ℝ} (hh : 0 ≤ h) :
    Real.exp (-h) * (1 - Real.exp (-rate * h)) ≤
      contactSemigroup G rate h (fun η ↦ coalescingHitting η {v}) {u} := by
  classical
  have hsub := le_contactSemigroup_of_edge_subsol hadj hrate hh
    (coalescingHitting_mono_left {v}) (c₁₁ := fun τ ↦ Real.exp (-1 * τ))
    (c₁₀ := fun τ ↦ Real.exp (-1 * τ) - Real.exp (-(1 + rate) * τ))
    (c₀₁ := fun τ ↦ Real.exp (-(1 + rate) * τ)) (fun s ↦ hasDerivAt_exp_const_mul (-1) s)
    (fun s ↦ (hasDerivAt_exp_const_mul (-1) s).fun_sub (hasDerivAt_exp_const_mul (-(1 + rate)) s))
    (fun s ↦ hasDerivAt_exp_const_mul (-(1 + rate)) s) (fun _ hs ↦ by linarith [hs.1])
    (fun _ hs ↦ by linarith [hs.1]) (fun s hs ↦ by nlinarith [Real.exp_nonneg (-1 * s), hs.1])
    (fun η ↦ by rw [coalescingHitting_singleton_right]; split_ifs <;> simp) {u}
  have hexp : Real.exp (-(1 + rate) * h) = Real.exp (-h) * Real.exp (-rate * h) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [Finset.mem_singleton, hadj.ne.symm, ↓reduceIte, neg_one_mul] at hsub; linarith

/-- **Two-site full-infection gate bound**: when $u \sim_G v$, $\lambda \ge 1$, $h \ge 0$, and
$u \in \xi \lor v \in \xi$, $(P_h^{G, \lambda} \mathbf{1}_{\{\{u, v\} \subseteq \cdot\}})(\xi) \ge
e^{-2h} - e^{-(1 + \lambda)h}$. -/
theorem le_contactSemigroup_bothInfectedObs {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v)
    {rate : ℝ} (hrate : 1 ≤ rate) {h : ℝ} (hh : 0 ≤ h) {ξ : Finset V} (hξ : u ∈ ξ ∨ v ∈ ξ) :
    Real.exp (-2 * h) - Real.exp (-(1 + rate) * h) ≤
      contactSemigroup G rate h (bothInfectedObs u v) ξ := by
  classical
  have hd (s : ℝ) :=
    (hasDerivAt_exp_const_mul (-2) s).fun_sub (hasDerivAt_exp_const_mul (-(1 + rate)) s)
  have hsub := le_contactSemigroup_of_edge_subsol hadj (by linarith : 0 ≤ rate) hh
    (bothInfectedObs_mono u v) (c₁₁ := fun τ ↦ Real.exp (-2 * τ))
    (c₁₀ := fun τ ↦ Real.exp (-2 * τ) - Real.exp (-(1 + rate) * τ))
    (c₀₁ := fun τ ↦ Real.exp (-2 * τ) - Real.exp (-(1 + rate) * τ))
    (fun s ↦ hasDerivAt_exp_const_mul (-2) s) hd hd
    (fun s hs ↦ by linarith [Real.exp_le_exp.mpr (by nlinarith [hs.1] : -(1 + rate) * s ≤ -2 * s)])
    (fun s hs ↦ by linarith [Real.exp_nonneg (-2 * s), hs.1])
    (fun s hs ↦ by linarith [Real.exp_nonneg (-2 * s), hs.1]) (fun η ↦ by
      by_cases hu : u ∈ η <;> by_cases hv : v ∈ η <;> simp [bothInfectedObs_def, hu, hv]) ξ
  refine le_trans ?_ hsub; by_cases hu : u ∈ ξ <;> by_cases hv : v ∈ ξ <;>
    [(simp only [hu, hv, ↓reduceIte]; linarith [Real.exp_nonneg (-(1 + rate) * h)]);
     simp [hu, hv]; simp [hu, hv]; exact (hξ.elim hu hv).elim]

/-- `Set.indicator` formulation of the two-site full-infection gate bound. -/
theorem le_contactSemigroup_indicator_both_mem {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v)
    {rate : ℝ} (hrate : 1 ≤ rate) {h : ℝ} (hh : 0 ≤ h) {ξ : Finset V} (hξ : u ∈ ξ ∨ v ∈ ξ) :
    Real.exp (-2 * h) - Real.exp (-(1 + rate) * h) ≤
      contactSemigroup G rate h (Set.indicator {η : Finset V | u ∈ η ∧ v ∈ η} 1) ξ := by
  rw [← bothInfectedObs_eq_indicator]; exact le_contactSemigroup_bothInfectedObs hadj hrate hh hξ

/-- **Uniform finite-graph exponential extinction**: for every finite graph $G$ and $\lambda$, there
exists $\delta \in (0, 1]$ with $(P_1^{G, \lambda} \mathbf{1}_{\mathrm{surv}})(\xi) \le 1 - \delta$
and $(P_t^{G, \lambda} \mathbf{1}_{\mathrm{surv}})(\xi) \le (1 - \delta)^{\lfloor t \rfloor}$
($t \ge 0$). -/
theorem exists_contactSemigroup_one_contactSurvObs_le (G : SimpleGraph V) (rate : ℝ) :
    ∃ δ ∈ Set.Ioc (0 : ℝ) 1, (∀ ξ : Finset V, contactSemigroup G rate 1 contactSurvObs ξ ≤ 1 - δ) ∧
      ∀ (ξ : Finset V) ⦃t : ℝ⦄, 0 ≤ t →
        contactSemigroup G rate t contactSurvObs ξ ≤ (1 - δ) ^ ⌊t⌋₊ := by
  classical
  let q := contactJumpRate G rate; let Λ := unifClockRate q; let K := unifStepCLM q
  let N := Fintype.card V; let extObs : Finset V → ℝ := fun η ↦ 1 - contactSurvObs η
  have hΛpos : 0 < Λ := unifClockRate_pos q; have hext_empty : extObs ∅ = 1 := by simp [extObs]
  have hext_nn (η : Finset V) : 0 ≤ extObs η := sub_nonneg.mpr (contactSurvObs_le_one η)
  have hrec_le {g : Finset V → ℝ} (hg : ∀ ζ, 0 ≤ g ζ) (u : V) (η : Finset V) :
      Λ⁻¹ * g (contactRecoveryJump u η) ≤ K g η := by
    obtain ⟨hdiag, heq⟩ := unifStepCLM_contactJumpRate_eq G rate g η
    have ha : 0 ≤ Λ⁻¹ * max rate 0 * ∑ w : V, ∑ v : V,
        if G.Adj w v then g (contactArrowJump G w v η) else 0 :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr hΛpos.le) (le_max_right rate 0))
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
          split_ifs <;> [exact hg _; exact le_rfl])
    have hs := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun w _ ↦ hg (contactRecoveryJump w η)) (Finset.mem_univ u))
      (inv_nonneg.mpr hΛpos.le)
    change Λ⁻¹ * g (contactRecoveryJump u η) ≤ unifStepCLM q g η
    rw [heq]; linarith [mul_nonneg hdiag (hg η)]
  have hK_empty (k : ℕ) : (K ^ k) extObs ∅ = 1 := Nat.rec hext_empty (fun k ih ↦ by
    rw [show K ^ (k + 1) = K * K ^ k from pow_succ' K k, mul_apply_eq_comp]
    change unifStepCLM q ((K ^ k) extObs) ∅ = 1; rw [unifStepCLM_apply, ← contactGenerator_def,
      contactGenerator_empty, mul_zero, add_zero, ih]) k
  have hstep_card (k : ℕ) : ∀ ⦃η : Finset V⦄, η.card ≤ k → (Λ⁻¹) ^ k ≤ (K ^ k) extObs η := by
    induction k with
    | zero => intro η hη; rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hη)]; simp [hext_empty]
    | succ k ih =>
      intro η hη; by_cases hne : η.Nonempty
      · obtain ⟨u, hu⟩ := hne; have hc : (contactRecoveryJump u η).card ≤ k := by
          rw [contactRecoveryJump_def, Finset.card_erase_of_mem hu]; omega
        rw [pow_succ', show K ^ (k + 1) = K * K ^ k from pow_succ' K k, mul_apply_eq_comp]
        exact (mul_le_mul_of_nonneg_left (ih hc) (inv_nonneg.mpr hΛpos.le)).trans <|
          hrec_le (unifStepCLM_pow_nonneg (hasNonnegOffDiag_contactJumpRate G rate) k hext_nn) u η
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, hK_empty (k + 1)]
        exact pow_le_one₀ (inv_nonneg.mpr hΛpos.le) (inv_le_one_of_one_le₀ (one_le_unifClockRate q))
  let δ : ℝ := Real.exp (-Λ) / (N.factorial : ℝ); have hδ_pos : 0 < δ :=
    div_pos (Real.exp_pos _) (Nat.cast_pos.mpr N.factorial_pos)
  have hP1 (ξ : Finset V) : contactSemigroup G rate 1 contactSurvObs ξ ≤ 1 - δ := by
    have hw (n : ℕ) : 0 ≤ Real.exp (-Λ * 1) * ((Λ * 1) ^ n / (n.factorial : ℝ)) := mul_nonneg
      (Real.exp_nonneg _) (div_nonneg (pow_nonneg (mul_nonneg hΛpos.le zero_le_one) n)
        (Nat.cast_nonneg _))
    have hsingle := sum_le_hasSum ({N} : Finset ℕ) (fun n _ ↦ mul_nonneg (hw n)
      (unifStepCLM_pow_nonneg (hasNonnegOffDiag_contactJumpRate G rate) n hext_nn ξ))
      (hasSum_jumpSemigroup_unif q 1 extObs ξ); rw [Finset.sum_singleton] at hsingle
    have hcoeff : Real.exp (-Λ * 1) * ((Λ * 1) ^ N / (N.factorial : ℝ)) * (Λ⁻¹) ^ N = δ := by
      have hp : Λ ^ N * (Λ⁻¹) ^ N = 1 := by rw [← mul_pow, mul_inv_cancel₀ hΛpos.ne', one_pow]
      rw [mul_one, mul_one, mul_div_assoc', mul_div_right_comm, mul_assoc, hp, mul_one]
    have hle_N : δ ≤ Real.exp (-Λ * 1) * ((Λ * 1) ^ N / (N.factorial : ℝ)) * (K ^ N) extObs ξ := by
      rw [← hcoeff]; exact mul_le_mul_of_nonneg_left (hstep_card N ξ.card_le_univ) (hw N)
    have hlin : jumpSemigroup q 1 extObs ξ = 1 - contactSemigroup G rate 1 contactSurvObs ξ := by
      change jumpSemigroup q 1 ((fun _ ↦ (1 : ℝ)) - contactSurvObs) ξ = _
      rw [map_sub, Pi.sub_apply, jumpSemigroup_const, contactSemigroup_def]
    linarith [hle_N.trans hsingle]
  have hδ_le_one : δ ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 - δ by simpa using hP1 ∅]
  have hiter (n : ℕ) (ξ : Finset V) :
      contactSemigroup G rate (n : ℝ) contactSurvObs ξ ≤ (1 - δ) ^ n := by
    induction n generalizing ξ with
    | zero => simp [contactSurvObs_le_one]
    | succ n ih =>
      rw [Nat.cast_succ, add_comm (n : ℝ) 1, contactSemigroup_add, pow_succ']
      refine (contactSemigroup_mono_fun G rate zero_le_one
        (g := ((1 - δ) ^ n) • contactSurvObs) (fun η ↦ ?_) ξ).trans ?_
      · by_cases hη : η.Nonempty <;> [simp [contactSurvObs_of_nonempty hη, ih η];
          simp [Finset.not_nonempty_iff_eq_empty.mp hη]]
      · rw [contactSemigroup_def, map_smul, Pi.smul_apply, smul_eq_mul, ← contactSemigroup_def]
        simpa [mul_comm] using
          mul_le_mul_of_nonneg_left (hP1 ξ) (pow_nonneg (sub_nonneg.mpr hδ_le_one) n)
  exact ⟨δ, ⟨hδ_pos, hδ_le_one⟩, hP1, fun ξ t ht ↦ (contactSemigroup_contactSurvObs_anti G rate
    (Nat.cast_nonneg ⌊t⌋₊) (Nat.floor_le ht) ξ).trans (hiter ⌊t⌋₊ ξ)⟩

/-- Extinction as $t \to \infty$: $(P_t^{G, \lambda} \mathbf{1}_{\mathrm{surv}})(\xi_0) \to 0$. -/
theorem tendsto_contactSemigroup_contactSurvObs_atTop (G : SimpleGraph V) (rate : ℝ)
    (ξ₀ : Finset V) : Filter.Tendsto (fun t : ℝ ↦ contactSemigroup G rate t contactSurvObs ξ₀)
      Filter.atTop (nhds 0) := by
  obtain ⟨δ, ⟨hδ₀, hδ₁⟩, -, hbound⟩ := exists_contactSemigroup_one_contactSurvObs_le G rate
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hδ₁) (by linarith)).comp
      tendsto_nat_floor_atTop) ?_ ?_ <;>
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht <;>
    [exact contactSemigroup_contactSurvObs_nonneg G rate ht ξ₀; exact hbound ξ₀ ht]
end ContactOperators

section ProductAndInduce
/-- Restriction $\eta \cap S$ of $\eta \in \mathrm{Finset}\,V$ to $S \subseteq V$ in `Finset S`. -/
def restrictFinset {V : Type*} (S : Set V) [Fintype S] (η : Finset V) : Finset S := by
  classical exact Finset.univ.filter fun x : S ↦ x.val ∈ η

/-- Membership characterization for `restrictFinset S η`. -/
@[simp, grind =] theorem mem_restrictFinset {V : Type*} {S : Set V} [Fintype S] {η : Finset V}
    {x : S} : x ∈ restrictFinset S η ↔ x.val ∈ η := by classical simp [restrictFinset]

/-- Definitional expansion of `restrictFinset S η` via `Finset.filter`. -/
theorem restrictFinset_def {V : Type*} (S : Set V) [Fintype S] [DecidableEq V] (η : Finset V) :
    restrictFinset S η = Finset.univ.filter fun x : S ↦ x.val ∈ η := by ext x; simp

/-- Restricting the empty finite set to `S` yields `∅`. -/
@[simp] theorem restrictFinset_empty {V : Type*} (S : Set V) [Fintype S] :
    restrictFinset S (∅ : Finset V) = ∅ := by ext x; simp

/-- Inclusion monotonicity of `restrictFinset S`. -/
theorem restrictFinset_mono {V : Type*} (S : Set V) [Fintype S] : Monotone (restrictFinset S) :=
  fun _ _ h _ hx ↦ mem_restrictFinset.mpr (h (mem_restrictFinset.mp hx))

private theorem restrictFinset_contactRecoveryJump_of_mem {V : Type*} {S : Set V} [Fintype S]
    {u : V} (hu : u ∈ S) (η : Finset V) : restrictFinset S (contactRecoveryJump u η) =
      contactRecoveryJump ⟨u, hu⟩ (restrictFinset S η) := by ext x; simp [Subtype.ext_iff]

private theorem restrictFinset_contactRecoveryJump_of_notMem {V : Type*} {S : Set V} [Fintype S]
    {u : V} (hu : u ∉ S) (η : Finset V) :
    restrictFinset S (contactRecoveryJump u η) = restrictFinset S η := by
  ext x; simp only [mem_restrictFinset, mem_contactRecoveryJump, and_iff_left_iff_imp]
  rintro _ hxu; exact hu (hxu ▸ x.property)

private theorem restrictFinset_contactArrowJump_of_mem {V : Type*} (G : SimpleGraph V)
    {S : Set V} [Fintype S] {u v : V} (hu : u ∈ S) (hv : v ∈ S) (η : Finset V) :
    restrictFinset S (contactArrowJump G u v η) =
      contactArrowJump (G.induce S) ⟨u, hu⟩ ⟨v, hv⟩ (restrictFinset S η) := by
  ext x; simp [Subtype.ext_iff]

private theorem restrictFinset_contactArrowJump_of_right_notMem {V : Type*} (G : SimpleGraph V)
    {S : Set V} [Fintype S] (u : V) {v : V} (hv : v ∉ S) (η : Finset V) :
    restrictFinset S (contactArrowJump G u v η) = restrictFinset S η := by
  ext x; simp only [mem_restrictFinset, mem_contactArrowJump, or_iff_left_iff_imp]
  rintro ⟨hxv, -⟩; exact (hv (hxv ▸ x.property)).elim
section FiniteGraphFactorization
variable {V : Type*} [Fintype V]
private theorem prod_sub_prod_of_eq_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (i : ι) (h : ∀ j ∈ Finset.univ.erase i, a j = b j) :
    (∏ j : ι, a j) - (∏ j : ι, b j) = (∏ j ∈ Finset.univ.erase i, b j) * (a i - b i) := by
  rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i), Finset.prod_congr rfl h]; ring

/-- **Product factorization across pairwise disjoint edge-closed blocks**: when $(B_i)$ are
pairwise disjoint and every edge of $G$ lies inside a single block, $P_t^{G, \lambda}$ factors
across $G[B_i]$ for all $t \in \mathbb{R}$. -/
theorem contactSemigroup_prod_blocks {ι : Type*} [Fintype ι] (G : SimpleGraph V) (rate : ℝ)
    (B : ι → Set V) [∀ i, Fintype (B i)] (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hedge : ∀ ⦃u v : V⦄, G.Adj u v → ∃ i, u ∈ B i ∧ v ∈ B i)
    (f : ∀ i, Finset (B i) → ℝ) (t : ℝ) (ξ : Finset V) :
    contactSemigroup G rate t (fun η ↦ ∏ i : ι, f i (restrictFinset (B i) η)) ξ =
      ∏ i : ι, contactSemigroup (G.induce (B i)) rate t (f i) (restrictFinset (B i) ξ) := by
  classical
  symm
  let g (i : ι) (s : ℝ) := contactSemigroup (G.induce (B i)) rate s (f i)
  let U (s : ℝ) (η : Finset V) := ∏ i : ι, g i s (restrictFinset (B i) η)
  let P_er (s : ℝ) (η : Finset V) (i : ι) := ∏ j ∈ Finset.univ.erase i,
    g j s (restrictFinset (B j) η)
  let U' (s : ℝ) (η : Finset V) :=
    ∑ i : ι, P_er s η i * contactGenerator (G.induce (B i)) rate (g i s) (restrictFinset (B i) η)
  have hderiv (s : ℝ) (η : Finset V) : HasDerivAt (fun r ↦ U r η) (U' s η) s := by
    simpa only [U, U', P_er, smul_eq_mul] using
      HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i r ↦ g i r (restrictFinset (B i) η))
        fun i _ ↦ hasDerivAt_contactSemigroup (G.induce (B i)) rate (f i) (restrictFinset (B i) η) s
  have h := eq_jumpSemigroup_of_hasDerivAt_eq (contactJumpRate G rate) hderiv (fun s η ↦ ?_) t ξ
  · simpa [U, g, contactSemigroup_def] using h
  · rw [← contactGenerator_def, contactGenerator_eq_sum]
    have hrec : ∑ u : V, (U s (contactRecoveryJump u η) - U s η) = ∑ i : ι, P_er s η i * ∑ u : B i,
          (g i s (contactRecoveryJump u (restrictFinset (B i) η)) -
            g i s (restrictFinset (B i) η)) := by
      rw [sum_eq_sum_blocks B hdisj _ fun u hu ↦ sub_eq_zero.mpr <| Finset.prod_congr rfl fun i _ ↦
        by rw [restrictFinset_contactRecoveryJump_of_notMem (hu i)]]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl
        fun u _ ↦ ?_; change (∏ j : ι, g j s (restrictFinset (B j) (contactRecoveryJump u.val η))) -
        (∏ j : ι, g j s (restrictFinset (B j) η)) = _
      rw [← restrictFinset_contactRecoveryJump_of_mem u.property]
      exact prod_sub_prod_of_eq_erase _ _ i fun j hj ↦ by
        rw [restrictFinset_contactRecoveryJump_of_notMem
          (Set.disjoint_left.mp (hdisj (Finset.ne_of_mem_erase hj).symm) u.property)]
    have hdisj2 : Pairwise fun i j ↦ Disjoint (B i ×ˢ B i) (B j ×ˢ B j) := fun _ _ hij ↦
      Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ Set.disjoint_left.mp (hdisj hij) hp₁.1 hp₂.1
    have harr : ∑ u : V, ∑ v : V, (U s (contactArrowJump G u v η) - U s η) =
        ∑ i : ι, P_er s η i * ∑ u : B i, ∑ v : B i,
          (g i s (contactArrowJump (G.induce (B i)) u v (restrictFinset (B i) η)) -
            g i s (restrictFinset (B i) η)) := by
      rw [← Fintype.sum_prod_type fun p : V × V ↦ U s (contactArrowJump G p.1 p.2 η) - U s η,
        sum_eq_sum_blocks (fun i ↦ B i ×ˢ B i) hdisj2 _ fun p hp ↦ by
          rw [contactArrowJump_of_not_adj (fun ha ↦ let ⟨i, h₁, h₂⟩ := hedge ha; hp i ⟨h₁, h₂⟩),
            sub_self]]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      let eB : B i × B i ≃ ↑(B i ×ˢ B i) :=
        ⟨fun q ↦ ⟨(q.1.val, q.2.val), ⟨q.1.property, q.2.property⟩⟩, fun q ↦ (⟨q.val.1,
          q.property.1⟩, ⟨q.val.2, q.property.2⟩),
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← eB.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl
        fun u _ ↦ ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      change (∏ j : ι, g j s (restrictFinset (B j) (contactArrowJump G u.val v.val η))) -
        (∏ j : ι, g j s (restrictFinset (B j) η)) = _
      rw [← restrictFinset_contactArrowJump_of_mem G u.property v.property]
      exact prod_sub_prod_of_eq_erase _ _ i fun j hj ↦ by
        rw [restrictFinset_contactArrowJump_of_right_notMem G u.val
          (Set.disjoint_left.mp (hdisj (Finset.ne_of_mem_erase hj).symm) v.property)]
    rw [hrec, harr, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [contactGenerator_eq_sum]; ring

/-- **Induced-subgraph consistency**: on `(G.induce U).spanningCoe`, observables pulled back along
`restrictFinset U` evolve under `contactSemigroup (G.induce U)` for all $t \in \mathbb{R}$. -/
theorem contactSemigroup_spanningCoe_induce (G : SimpleGraph V) (rate : ℝ) (U : Set V) [Fintype U]
    (f : Finset U → ℝ) (t : ℝ) (ξ : Finset V) :
    contactSemigroup (G.induce U).spanningCoe rate t (fun η ↦ f (restrictFinset U η)) ξ =
      contactSemigroup (G.induce U) rate t f (restrictFinset U ξ) := by
  simpa [SimpleGraph.induce_spanningCoe] using contactSemigroup_prod_blocks (G.induce U).spanningCoe
    rate (fun _ : Unit ↦ U) (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
    (fun _ _ ⟨_, x, y, _, hr₁, hr₂⟩ ↦ ⟨(), hr₁ ▸ x.property, hr₂ ▸ y.property⟩) (fun _ ↦ f) t ξ

/-- **Induced-subgraph survival monotonicity**: for $t \ge 0$, `contactSemigroup` survival on
`G.induce U` from `restrictFinset U ξ` is bounded above by survival on `G` from `ξ`. -/
theorem contactSemigroup_induce_contactSurvObs_le (G : SimpleGraph V) (rate : ℝ) (U : Set V)
    [Fintype U] {t : ℝ} (ht : 0 ≤ t) (ξ : Finset V) :
    contactSemigroup (G.induce U) rate t contactSurvObs (restrictFinset U ξ) ≤
      contactSemigroup G rate t contactSurvObs ξ := by
  rw [← contactSemigroup_spanningCoe_induce G rate U contactSurvObs t ξ]
  have hobs (η : Finset V) : contactSurvObs (restrictFinset U η) ≤ contactSurvObs η := by
    by_cases h : (restrictFinset U η).Nonempty
    · obtain ⟨x, hx⟩ := h; rw [contactSurvObs_of_nonempty ⟨x, hx⟩,
        contactSurvObs_of_nonempty ⟨x.val, mem_restrictFinset.mp hx⟩]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, contactSurvObs_empty]
      exact contactSurvObs_nonneg η
  exact (contactSemigroup_mono_fun (G.induce U).spanningCoe rate ht hobs ξ).trans
    (contactSemigroup_le_of_le contactSurvObs_mono (G.spanningCoe_induce_le U) le_rfl ht ξ)
end FiniteGraphFactorization
end ProductAndInduce

section GraphTransport
variable {V W : Type*} [Fintype V] [Fintype W]
/-- Graph isomorphism equivariance of `ProbabilityTheory.contactSemigroup`. -/
theorem _root_.SimpleGraph.Iso.contactSemigroup_eq {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (rate t : ℝ) (f : Finset W → ℝ) (ξ : Finset V) :
    ProbabilityTheory.contactSemigroup G₁ rate t (fun η ↦ f (η.map e.toEquiv.toEmbedding)) ξ =
      ProbabilityTheory.contactSemigroup G₂ rate t f (ξ.map e.toEquiv.toEmbedding) := by
  symm; have h := eq_jumpSemigroup_of_hasDerivAt_eq (contactJumpRate G₁ rate)
    (u := fun s η ↦ contactSemigroup G₂ rate s f (η.map e.toEquiv.toEmbedding))
    (u' := fun s η ↦ contactGenerator G₂ rate (contactSemigroup G₂ rate s f)
      (η.map e.toEquiv.toEmbedding))
    (fun s η ↦ hasDerivAt_contactSemigroup G₂ rate f (η.map e.toEquiv.toEmbedding) s)
    (fun s η ↦ ?_) t ξ
  · change contactSemigroup G₂ rate t f (ξ.map e.toEquiv.toEmbedding) =
      jumpSemigroup (contactJumpRate G₁ rate) t
        (fun η ↦ contactSemigroup G₂ rate 0 f (η.map e.toEquiv.toEmbedding)) ξ at h
    rw [← contactSemigroup_def] at h; simpa only [contactSemigroup_zero] using h
  · let g := contactSemigroup G₂ rate s f; let η' : Finset W := η.map e.toEquiv.toEmbedding
    change contactGenerator G₂ rate g η' =
      contactGenerator G₁ rate (fun ζ ↦ g (ζ.map e.toEquiv.toEmbedding)) η
    rw [contactGenerator_eq_sum, contactGenerator_eq_sum]; symm
    have hmem (Ξ : Finset V) (z : V) : e z ∈ Ξ.map e.toEquiv.toEmbedding ↔ z ∈ Ξ := by
      simpa using Finset.mem_map' e.toEquiv.toEmbedding (a := z) (s := Ξ)
    have hrec (u : V) : (contactRecoveryJump u η).map e.toEquiv.toEmbedding =
        contactRecoveryJump (e u) η' := by
      ext y; obtain ⟨x, rfl⟩ := e.surjective y; change e x ∈ _ ↔ _
      rw [hmem, mem_contactRecoveryJump, mem_contactRecoveryJump, hmem, e.injective.ne_iff]
    have harr (u v : V) : (contactArrowJump G₁ u v η).map e.toEquiv.toEmbedding =
        contactArrowJump G₂ (e u) (e v) η' := by
      ext y; obtain ⟨x, rfl⟩ := e.surjective y; change e x ∈ _ ↔ _
      rw [hmem, mem_contactArrowJump, mem_contactArrowJump, hmem, hmem, e.injective.eq_iff,
        e.map_adj_iff]
    refine congrArg₂ _ ?_ (congrArg _ ?_)
    · rw [Finset.sum_congr rfl fun u _ ↦ by rw [hrec]]
      exact e.toEquiv.sum_comp fun w ↦ g (contactRecoveryJump w η') - g η'
    · have hinner (u : V) : (∑ v : V, (g ((contactArrowJump G₁ u v η).map e.toEquiv.toEmbedding) -
          g η')) = ∑ w₂ : W, (g (contactArrowJump G₂ (e u) w₂ η') - g η') := by
        rw [Finset.sum_congr rfl fun v _ ↦ by rw [harr u v]]
        exact e.toEquiv.sum_comp fun w₂ ↦ g (contactArrowJump G₂ (e u) w₂ η') - g η'
      rw [Finset.sum_congr rfl fun u _ ↦ hinner u]
      exact e.toEquiv.sum_comp fun w₁ ↦ ∑ w₂ : W, (g (contactArrowJump G₂ w₁ w₂ η') - g η')

/-- Injective graph homomorphism survival comparison for $t \ge 0$ along $G_1 \to_g G_2$. -/
theorem _root_.SimpleGraph.Hom.contactSemigroup_contactSurvObs_le_of_injective
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (φ : G₁ →g G₂) (hφ : Function.Injective φ)
    (rate : ℝ) {t : ℝ} (ht : 0 ≤ t) (ξ : Finset V) :
    ProbabilityTheory.contactSemigroup G₁ rate t contactSurvObs ξ ≤
      ProbabilityTheory.contactSemigroup G₂ rate t contactSurvObs (ξ.map ⟨φ, hφ⟩) := by
  classical
  let U : Set W := Set.range φ; let eV : V ≃ U := Equiv.ofInjective φ hφ
  let H : SimpleGraph V := (G₂.induce U).comap eV
  let iso : H ≃g G₂.induce U := { toEquiv := eV, map_rel_iff' := Iff.rfl }
  have hsurv_map (η : Finset V) :
      contactSurvObs (η.map iso.toEquiv.toEmbedding) = contactSurvObs η := by
    by_cases h : η.Nonempty <;>
      [rw [contactSurvObs_of_nonempty h.map, contactSurvObs_of_nonempty h];
       simp [Finset.not_nonempty_iff_eq_empty.mp h]]
  let ξ' := ξ.map ⟨φ, hφ⟩
  have hrestrict : ξ.map iso.toEquiv.toEmbedding = restrictFinset U ξ' := by
    ext x; obtain ⟨z, rfl⟩ := eV.surjective x
    have hm₁ : iso.toEquiv z ∈ ξ.map iso.toEquiv.toEmbedding ↔ z ∈ ξ :=
      Finset.mem_map' iso.toEquiv.toEmbedding
    have hm₂ : φ z ∈ ξ' ↔ z ∈ ξ := Finset.mem_map' ⟨φ, hφ⟩
    exact hm₁.trans <| hm₂.symm.trans (by
      rw [mem_restrictFinset, congrArg Subtype.val (Equiv.ofInjective_apply φ hφ z)])
  refine (contactSemigroup_le_of_le (G₂ := H) contactSurvObs_mono (fun _ _ hadj ↦ φ.map_adj hadj)
    le_rfl ht ξ).trans ?_
  rw [show contactSurvObs = fun η ↦ contactSurvObs (η.map iso.toEquiv.toEmbedding) from
    funext fun η ↦ (hsurv_map η).symm, iso.contactSemigroup_eq, hrestrict]
  exact contactSemigroup_induce_contactSurvObs_le G₂ rate U ht ξ'
end GraphTransport

section Witnesses
variable {V : Type*} [Fintype V] [Nontrivial V]
/-- Positive non-vacuity witness on any finite nontrivial vertex type $V$ on $G = \top$. -/
theorem exists_contactSemigroup_pos_and_lt_one : ∃ (G : SimpleGraph V) (u v : V), u ≠ v ∧
      G.Adj u v ∧ 0 < contactSemigroup G 1 1 (fun η ↦ coalescingHitting η {v}) {u} ∧
      contactSemigroup G 1 1 contactSurvObs {u} < 1 ∧
      contactSemigroup G 1 1 contactSurvObs ∅ = 0 := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V; have hadj : (⊤ : SimpleGraph V).Adj u v := huv
  obtain ⟨δ, ⟨hδ₀, -⟩, hP1, -⟩ :=
    exists_contactSemigroup_one_contactSurvObs_le (⊤ : SimpleGraph V) 1
  exact ⟨⊤, u, v, huv, hadj, (mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (by norm_num)))).trans_le (le_contactSemigroup_coalescingHitting_singleton hadj zero_le_one
    zero_le_one), by linarith [hP1 {u}], by simp⟩

/-- Separation witness on any finite nontrivial $V$: on $\bot$, infection never spreads. -/
theorem exists_contactSemigroup_bot_eq_zero : ∃ u v : V, u ≠ v ∧ ∀ t : ℝ,
      contactSemigroup (⊥ : SimpleGraph V) 1 t (fun η ↦ coalescingHitting η {v}) {u} = 0 := by
  classical
  obtain ⟨u, v, huv⟩ := exists_pair_ne V; refine ⟨u, v, huv, fun t ↦ ?_⟩
  let S : Set V := {v}; have hspan : ((⊥ : SimpleGraph V).induce S).spanningCoe = ⊥ :=
    eq_bot_iff.mpr ((⊥ : SimpleGraph V).spanningCoe_induce_le S)
  have hobs (η : Finset V) : coalescingHitting η {v} = contactSurvObs (restrictFinset S η) := by
    rw [coalescingHitting_singleton_right]; by_cases hv : v ∈ η
    · simp [hv, contactSurvObs_of_nonempty (ξ := restrictFinset S η)
        ⟨⟨v, Set.mem_singleton v⟩, mem_restrictFinset.mpr hv⟩]
    · simp [hv, show restrictFinset S η = ∅ by ext ⟨w, hw⟩; simp [show w = v by simpa [S] using hw,
        hv]]
  have hu_empty : restrictFinset S ({u} : Finset V) = ∅ := by
    ext ⟨w, hw⟩; simp [show w = v by simpa [S] using hw, huv.symm]
  simp_rw [hobs]; rw [← hspan, contactSemigroup_spanningCoe_induce ⊥ 1 S contactSurvObs t {u},
    hu_empty, contactSemigroup_empty, contactSurvObs_empty]
end Witnesses
end ProbabilityTheory
end
