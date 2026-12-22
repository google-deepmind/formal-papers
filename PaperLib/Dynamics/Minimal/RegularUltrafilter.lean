module

public import PaperLib.Dynamics.Minimal.UniversalAmbit

import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Regular Ultrafilters and the Canonical Universal Ambit

This module develops the theory of regular ultrafilters on a topological additive group $G$
(Samuel, 1948; Ellis, 1969; Auslander, 1988) and constructs an explicit pointed equivariant
homeomorphism between the space of regular ultrafilters on $G$ and the canonical universal ambit
`AddAction.UniversalAmbit`.

## Main declarations

- `AddAction.StrongInclusion`: strong inclusion $F \Subset U$ between a closed set $F$ and an
  open set $U$ in a topological additive group $G$.
- `AddAction.exists_rightUniformCont_of_strongInclusion`: Urysohn-type lemma producing a right
  uniformly continuous function $f : G \to [0, 1]$ separating $F$ and $U^c$ whenever $F \Subset U$.
- `AddAction.RegularUltrafilter`: regular ultrafilters of nonempty open subsets of $G$.
- `AddAction.RegularUltrafilter.principal`, `AddAction.RegularUltrafilter.leftTranslate`:
  principal regular ultrafilters and the left $G$-action by translation.
- `AddAction.RegularUltrafilter.basicOpen`,
  `AddAction.RegularUltrafilter.isTopologicalBasis_basicOpen`,
  `AddAction.RegularUltrafilter.instT2Space`,
  `AddAction.RegularUltrafilter.instCompactSpace`,
  `AddAction.RegularUltrafilter.instContinuousVAdd`: compact Hausdorff $G$-flow structure on
  `RegularUltrafilter G`.
- `AddAction.RegularUltrafilter.toUniversalAmbit`,
  `AddAction.RegularUltrafilter.fromUniversalAmbit`,
  `AddAction.RegularUltrafilter.homeomorphUniversalAmbit`,
  `AddAction.RegularUltrafilter.ambitEquivUniversalAmbit`,
  `AddAction.isUniversalAmbit_regularUltrafilter`: isomorphism with `AddAction.UniversalAmbit` and
  universality of `(RegularUltrafilter G, principal 0)`.

## References

* Ankit Vishnubhotla, *Minimal Dynamical System for $\mathbb{R}^n$*, arXiv:2211.16413 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped Pointwise Topology

universe u

namespace AddAction

/-! ### Section 1: Strong Inclusion and Right Uniformly Continuous Separation -/

section StrongInclusion

/-- A closed set $F$ is *strongly included* in an open set $U$ in a topological additive group $G$
(written $F \Subset U$) if there exists an open neighborhood $V$ of $0$ with $V + F \subseteq U$. -/
@[expose]
def StrongInclusion {G : Type*} [AddGroup G] [TopologicalSpace G] (F U : Set G) : Prop :=
  IsClosed F ∧ IsOpen U ∧ ∃ V : Set G, IsOpen V ∧ (0 : G) ∈ V ∧ V + F ⊆ U

/-- Definitional unfolding of `AddAction.StrongInclusion`. -/
lemma strongInclusion_def {G : Type*} [AddGroup G] [TopologicalSpace G] (F U : Set G) :
    StrongInclusion F U =
      (IsClosed F ∧ IsOpen U ∧ ∃ V : Set G, IsOpen V ∧ (0 : G) ∈ V ∧ V + F ⊆ U) := rfl

/-- Characterization of `AddAction.StrongInclusion`. -/
theorem strongInclusion_iff {G : Type*} [AddGroup G] [TopologicalSpace G] {F U : Set G} :
    StrongInclusion F U ↔
      IsClosed F ∧ IsOpen U ∧ ∃ V : Set G, IsOpen V ∧ (0 : G) ∈ V ∧ V + F ⊆ U := Iff.rfl

/-- The left set in a strong inclusion is closed. -/
theorem StrongInclusion.isClosed {G : Type*} [AddGroup G] [TopologicalSpace G] {F U : Set G}
    (h : StrongInclusion F U) : IsClosed F := h.1

/-- The right set in a strong inclusion is open. -/
theorem StrongInclusion.isOpen {G : Type*} [AddGroup G] [TopologicalSpace G] {F U : Set G}
    (h : StrongInclusion F U) : IsOpen U := h.2.1

/-- Strong inclusion implies inclusion: $F \Subset U \implies F \subseteq U$. -/
theorem StrongInclusion.subset {G : Type*} [AddGroup G] [TopologicalSpace G] {F U : Set G}
    (h : StrongInclusion F U) : F ⊆ U := by
  obtain ⟨_, _, V, _, hV0, hVU⟩ := h
  intro x hx
  have hmem : (0 : G) + x ∈ V + F := Set.add_mem_add hV0 hx
  rw [zero_add] at hmem
  exact hVU hmem

/-- Strong inclusion is closed under finite intersections. -/
theorem StrongInclusion.inter {G : Type*} [AddGroup G] [TopologicalSpace G]
    {F₁ F₂ U₁ U₂ : Set G} (h₁ : StrongInclusion F₁ U₁) (h₂ : StrongInclusion F₂ U₂) :
    StrongInclusion (F₁ ∩ F₂) (U₁ ∩ U₂) := by
  obtain ⟨hF₁, hU₁, V₁, hV₁o, hV₁0, hV₁⟩ := h₁
  obtain ⟨hF₂, hU₂, V₂, hV₂o, hV₂0, hV₂⟩ := h₂
  refine ⟨hF₁.inter hF₂, hU₁.inter hU₂, V₁ ∩ V₂, hV₁o.inter hV₂o, ⟨hV₁0, hV₂0⟩, ?_⟩
  rintro _ ⟨v, hv, x, hx, rfl⟩
  exact ⟨hV₁ (Set.add_mem_add hv.1 hx.1), hV₂ (Set.add_mem_add hv.2 hx.2)⟩

/-- Monotonicity of strong inclusion with respect to closed subsets on the left and open supersets
on the right. -/
theorem StrongInclusion.mono {G : Type*} [AddGroup G] [TopologicalSpace G]
    {F₁ F₂ U₁ U₂ : Set G} (h : StrongInclusion F₁ U₁) (hF₂ : IsClosed F₂) (hU₂ : IsOpen U₂)
    (hF : F₂ ⊆ F₁) (hU : U₁ ⊆ U₂) : StrongInclusion F₂ U₂ := by
  obtain ⟨_, _, V, hVo, hV0, hVU⟩ := h
  refine ⟨hF₂, hU₂, V, hVo, hV0, ?_⟩
  exact (Set.add_subset_add_left hF).trans (hVU.trans hU)

/-- The empty set is strongly included in any open set. -/
theorem StrongInclusion.empty_left {G : Type*} [AddGroup G] [TopologicalSpace G] {U : Set G}
    (hU : IsOpen U) : StrongInclusion ∅ U :=
  ⟨isClosed_empty, hU, Set.univ, isOpen_univ, Set.mem_univ _, by simp⟩

/-- Any closed set is strongly included in `Set.univ`. -/
theorem StrongInclusion.univ_right {G : Type*} [AddGroup G] [TopologicalSpace G] {F : Set G}
    (hF : IsClosed F) : StrongInclusion F Set.univ :=
  ⟨hF, isOpen_univ, Set.univ, isOpen_univ, Set.mem_univ _, Set.subset_univ _⟩

/-- Left translation preserves strong inclusion on a topological additive group. -/
theorem StrongInclusion.leftTranslate {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {F U : Set G} (h : StrongInclusion F U) (g : G) :
    StrongInclusion (g +ᵥ F) (g +ᵥ U) := by
  obtain ⟨hF, hU, V, hVo, hV0, hVU⟩ := h
  refine ⟨(Homeomorph.addLeft g).isClosed_image.mpr hF,
    (Homeomorph.addLeft g).isOpen_image.mpr hU,
    (fun w : G ↦ -g + w + g) ⁻¹' V, ?_, ?_, ?_⟩
  · exact hVo.preimage ((continuous_const.add continuous_id).add continuous_const)
  · simpa using hV0
  · rintro _ ⟨w, hw, y, ⟨x, hx, rfl⟩, rfl⟩
    have hconj : (-g + w + g) + x ∈ V + F := Set.add_mem_add hw hx
    have hmem : g + ((-g + w + g) + x) ∈ g +ᵥ U :=
      Set.mem_image_of_mem _ (hVU hconj)
    simpa [add_assoc] using hmem

/-- Sublevel sets of a right uniformly continuous function satisfy strong inclusion:
$\{x \mid f(x) \le a\} \Subset \{x \mid f(x) < b\}$ whenever $a < b$. -/
theorem strongInclusion_le_lt_of_rightUniformCont {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {f : G → unitInterval} (hf : RightUniformCont G f)
    {a b : ℝ} (hab : a < b) :
    StrongInclusion {x : G | (f x : ℝ) ≤ a} {x : G | (f x : ℝ) < b} := by
  have hfcont : Continuous (fun x : G ↦ (f x : ℝ)) :=
    continuous_subtypeVal.comp hf.continuous
  refine ⟨isClosed_Iic.preimage hfcont, isOpen_Iio.preimage hfcont, ?_⟩
  obtain ⟨V, hVnhds, hV⟩ := hf (b - a) (sub_pos.mpr hab)
  obtain ⟨V₀, hV₀V, hV₀o, hV₀0⟩ := mem_nhds_iff.mp hVnhds
  refine ⟨V₀, hV₀o, hV₀0, ?_⟩
  rintro _ ⟨v, hv, x, hx, rfl⟩
  have hdist : dist (f (v + x) : ℝ) (f x : ℝ) < b - a := hV x v (hV₀V hv)
  have hle : (f (v + x) : ℝ) - (f x : ℝ) ≤ dist (f (v + x) : ℝ) (f x : ℝ) :=
    le_trans (le_abs_self _) (Real.dist_eq _ _).symm.le
  have hxa : (f x : ℝ) ≤ a := hx
  change (f (v + x) : ℝ) < b
  linarith

private lemma exists_symmetric_open_add_subset {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {W : Set G} (hWo : IsOpen W) (hW0 : (0 : G) ∈ W) :
    ∃ W' : Set G, IsOpen W' ∧ (0 : G) ∈ W' ∧ -W' = W' ∧ W' + W' ⊆ W := by
  have hcont : ContinuousAt (fun p : G × G ↦ p.1 + p.2) (0, 0) :=
    continuous_add.continuousAt
  have hmem : (fun p : G × G ↦ p.1 + p.2) ⁻¹' W ∈ 𝓝 ((0 : G), (0 : G)) :=
    hcont (hWo.mem_nhds (by simpa using hW0))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
  obtain ⟨U₁, hU₁, U₂, hU₂, hUsub⟩ := hmem
  obtain ⟨V₀, hV₀sub, hV₀o, hV₀0⟩ := mem_nhds_iff.mp (Filter.inter_mem hU₁ hU₂)
  refine ⟨V₀ ∩ -V₀, hV₀o.inter hV₀o.neg, ⟨hV₀0, by simpa using hV₀0⟩, ?_, ?_⟩
  · ext x
    simp [Set.mem_neg, and_comm]
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact hUsub (Set.mk_mem_prod (hV₀sub hx.1).1 (hV₀sub hy.1).2)

private noncomputable def halvingStep {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (S : {W : Set G // IsOpen W ∧ (0 : G) ∈ W ∧ -W = W}) :
    {W : Set G // IsOpen W ∧ (0 : G) ∈ W ∧ -W = W} :=
  let h := exists_symmetric_open_add_subset S.property.1 S.property.2.1
  ⟨Classical.choose h,
    (Classical.choose_spec h).1,
    (Classical.choose_spec h).2.1,
    (Classical.choose_spec h).2.2.1⟩

private noncomputable def halvingSeq {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (V₀ : Set G) (hVo : IsOpen V₀) (hV0 : (0 : G) ∈ V₀) :
    ℕ → {W : Set G // IsOpen W ∧ (0 : G) ∈ W ∧ -W = W}
  | 0 => ⟨V₀ ∩ -V₀, hVo.inter hVo.neg, ⟨hV0, by simpa using hV0⟩, by
      ext x; simp [Set.mem_neg, and_comm]⟩
  | n + 1 => halvingStep (halvingSeq V₀ hVo hV0 n)

private lemma halvingSeq_add_subset {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {V₀ : Set G} (hVo : IsOpen V₀) (hV0 : (0 : G) ∈ V₀) (n : ℕ) :
    (halvingSeq V₀ hVo hV0 (n + 1)).val + (halvingSeq V₀ hVo hV0 (n + 1)).val ⊆
      (halvingSeq V₀ hVo hV0 n).val := by
  let S := halvingSeq V₀ hVo hV0 n
  exact (Classical.choose_spec (exists_symmetric_open_add_subset S.property.1 S.property.2.1)).2.2.2

private def dyadicSet {G : Type*} [AddGroup G] (F U : Set G) (W : ℕ → Set G) :
    ℕ → ℕ → Set G
  | 0, 0 => F
  | 0, _ + 1 => U
  | n + 1, k =>
    if k % 2 = 0 then dyadicSet F U W n (k / 2)
    else W (n + 1) + dyadicSet F U W n (k / 2)

private lemma dyadicSet_two_pow {G : Type*} [AddGroup G] (F U : Set G) (W : ℕ → Set G) (n : ℕ) :
    dyadicSet F U W n (2 ^ n) = U := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have heven : (2 ^ (n + 1)) % 2 = 0 := by
      rw [pow_succ']
      exact Nat.mul_mod_right 2 (2 ^ n)
    have hdiv : (2 ^ (n + 1)) / 2 = 2 ^ n := by
      rw [pow_succ']
      exact Nat.mul_div_right (2 ^ n) (by norm_num)
    simp [dyadicSet, heven, hdiv, ih]

private lemma dyadicSet_scale {G : Type*} [AddGroup G] (F U : Set G) (W : ℕ → Set G)
    (m d k : ℕ) :
    dyadicSet F U W (m + d) (k * 2 ^ d) = dyadicSet F U W m k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, pow_succ, ← mul_assoc]
    have heven : (k * 2 ^ d * 2) % 2 = 0 := Nat.mul_mod_left _ 2
    have hdiv : (k * 2 ^ d * 2) / 2 = k * 2 ^ d := Nat.mul_div_cancel _ (by norm_num)
    simp [dyadicSet, heven, hdiv, ih]

private lemma add_dyadicSet_subset {G : Type*} [AddGroup G] {F U : Set G} {W : ℕ → Set G}
    (h0 : W 0 + F ⊆ U) (hstep : ∀ n, W (n + 1) + W (n + 1) ⊆ W n) :
    ∀ n k : ℕ, k < 2 ^ n → W n + dyadicSet F U W n k ⊆ dyadicSet F U W n (k + 1)
  | 0, k, hk => by
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    simpa [dyadicSet] using h0
  | n + 1, j, hj => by
    rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
    · have heven : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
      have hdiv : (2 * k) / 2 = k := Nat.mul_div_right k (by norm_num)
      have hodd : (2 * k + 1) % 2 = 1 := by omega
      have hdiv1 : (2 * k + 1) / 2 = k := by omega
      simp [dyadicSet, heven, hdiv, hodd, hdiv1]
    · have hlt : k < 2 ^ n := by
        rw [pow_succ'] at hj
        omega
      have hdiv1 : (2 * k + 1) / 2 = k := by omega
      have hdiv2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have hLHS : dyadicSet F U W (n + 1) (2 * k + 1) = W (n + 1) + dyadicSet F U W n k := by
        rw [dyadicSet, ite_eq_right_iff.mpr (by intro h; omega), hdiv1]
      have hRHS : dyadicSet F U W (n + 1) (2 * k + 1 + 1) = dyadicSet F U W n (k + 1) := by
        rw [dyadicSet, ite_eq_left_iff.mpr (by intro h; omega), hdiv2]
      rw [hLHS, hRHS]
      have hassoc : W (n + 1) + (W (n + 1) + dyadicSet F U W n k) =
          (W (n + 1) + W (n + 1)) + dyadicSet F U W n k := by
        ext z
        simp only [Set.mem_add]
        constructor
        · rintro ⟨w₁, hw₁, _, ⟨w₂, hw₂, y, hy, hy_eq⟩, hz_eq⟩
          refine ⟨w₁ + w₂, Set.add_mem_add hw₁ hw₂, y, hy, ?_⟩
          rw [← hz_eq, ← hy_eq, add_assoc]
        · rintro ⟨_, ⟨w₁, hw₁, w₂, hw₂, hw_eq⟩, y, hy, hz_eq⟩
          refine ⟨w₁, hw₁, w₂ + y, Set.add_mem_add hw₂ hy, ?_⟩
          rw [← hz_eq, ← hw_eq, add_assoc]
      rw [hassoc]
      exact (Set.add_subset_add_right (hstep n)).trans
        (add_dyadicSet_subset h0 hstep n k hlt)

private lemma dyadicSet_mono {G : Type*} [AddGroup G] {F U : Set G} {W : ℕ → Set G}
    (h0 : W 0 + F ⊆ U) (hW0 : ∀ n, (0 : G) ∈ W n)
    (hstep : ∀ n, W (n + 1) + W (n + 1) ⊆ W n) {n k₁ k₂ : ℕ}
    (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ 2 ^ n) :
    dyadicSet F U W n k₁ ⊆ dyadicSet F U W n k₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk₁₂
  induction d with
  | zero => simp
  | succ d ih =>
    have hk_le : k₁ + d ≤ 2 ^ n := by omega
    have hk_lt : k₁ + d < 2 ^ n := by omega
    refine (ih (Nat.le_add_right k₁ d) hk_le).trans ?_
    intro x hx
    have hmem : (0 : G) + x ∈ W n + dyadicSet F U W n (k₁ + d) :=
      Set.add_mem_add (hW0 n) hx
    rw [zero_add] at hmem
    exact add_dyadicSet_subset h0 hstep n (k₁ + d) hk_lt hmem

/-- **Urysohn separation for strong inclusion**: if $F \Subset U$ in a topological additive group
$G$, there exists a right uniformly continuous function $f : G \to [0, 1]$ satisfying $f|_F = 0$
and $f|_{U^c} = 1$. -/
theorem exists_rightUniformCont_of_strongInclusion {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {F U : Set G} (hSI : StrongInclusion F U) :
    ∃ f : G → unitInterval, RightUniformCont G f ∧ (∀ x ∈ F, f x = 0) ∧ (∀ x ∈ Uᶜ, f x = 1) := by
  obtain ⟨_, _, V₀, hVo, hV0, hVU⟩ := hSI
  let S := halvingSeq V₀ hVo hV0
  let W : ℕ → Set G := fun n ↦ (S n).val
  have hW_open : ∀ n, IsOpen (W n) := fun n ↦ (S n).property.1
  have hW0 : ∀ n, (0 : G) ∈ W n := fun n ↦ (S n).property.2.1
  have hW_symm : ∀ n, -W n = W n := fun n ↦ (S n).property.2.2
  have hW_step : ∀ n, W (n + 1) + W (n + 1) ⊆ W n := fun n ↦ halvingSeq_add_subset hVo hV0 n
  have h0 : W 0 + F ⊆ U := (Set.add_subset_add_right Set.inter_subset_left).trans hVU
  let D : G → Set ℝ := fun x ↦
    insert (1 : ℝ) {r : ℝ | ∃ n k : ℕ, k ≤ 2 ^ n ∧ x ∈ dyadicSet F U W n k ∧ r = (k : ℝ) / 2 ^ n}
  have hD_nonempty : ∀ x : G, (D x).Nonempty := fun x ↦ ⟨1, Set.mem_insert _ _⟩
  have hD_nonneg : ∀ x : G, ∀ r ∈ D x, (0 : ℝ) ≤ r := by
    rintro x r (rfl | ⟨n, k, _, _, rfl⟩)
    · exact zero_le_one
    · positivity
  have hD_le_one : ∀ x : G, sInf (D x) ≤ 1 := fun x ↦ csInf_le ⟨0, hD_nonneg x⟩ (Set.mem_insert _ _)
  have hD_zero_le : ∀ x : G, 0 ≤ sInf (D x) := fun x ↦ le_csInf (hD_nonempty x) (hD_nonneg x)
  let f : G → unitInterval := fun x ↦ ⟨sInf (D x), hD_zero_le x, hD_le_one x⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (2 : ℝ) / 2 ^ n < ε := by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < ε / 2)
      refine ⟨n, ?_⟩
      have hpow : (1 : ℝ) / (↑n + 1) ≥ 1 / 2 ^ n := by
        have h1 : (↑n + 1 : ℝ) ≤ 2 ^ n := by
          norm_cast
          exact Nat.lt_two_pow_self
        have h2 : (0 : ℝ) < ↑n + 1 := by positivity
        exact one_div_le_one_div_of_le h2 h1
      have hdiv : (2 : ℝ) / 2 ^ n = 2 * (1 / 2 ^ n) := by ring
      linarith
    have hbound : ∀ (x v : G), v ∈ W n → (f (v + x) : ℝ) ≤ (f x : ℝ) + 2 / 2 ^ n := by
      intro x v hv
      change sInf (D (v + x)) ≤ sInf (D x) + 2 / 2 ^ n
      rw [← sub_le_iff_le_add]
      refine le_csInf (hD_nonempty x) ?_
      rintro r (rfl | ⟨m, k, hkm, hxm, rfl⟩)
      · linarith [hD_le_one (v + x), show (0 : ℝ) ≤ 2 / 2 ^ n by positivity]
      · rw [sub_le_iff_le_add]
        by_cases hmn : m ≤ n
        · have hx_scale : x ∈ dyadicSet F U W n (k * 2 ^ (n - m)) := by
            have heq := dyadicSet_scale F U W m (n - m) k
            rw [Nat.add_sub_of_le hmn] at heq
            exact heq ▸ hxm
          let k₀ := k * 2 ^ (n - m)
          have hk₀_le : k₀ ≤ 2 ^ n := by
            calc k₀ = k * 2 ^ (n - m) := rfl
              _ ≤ 2 ^ m * 2 ^ (n - m) := Nat.mul_le_mul_right _ hkm
              _ = 2 ^ n := by rw [← pow_add, Nat.add_sub_of_le hmn]
          have hpow_eq : (2 : ℝ) ^ n = 2 ^ m * 2 ^ (n - m) := by
            exact_mod_cast
              (by rw [← pow_add, Nat.add_sub_of_le hmn] : 2 ^ n = 2 ^ m * 2 ^ (n - m))
          by_cases hk₀_eq : k₀ = 2 ^ n
          · have hr1 : (k : ℝ) / 2 ^ m = 1 := by
              have hk' : (k : ℝ) * 2 ^ (n - m) = 2 ^ n := by exact_mod_cast hk₀_eq
              have hne : (2 : ℝ) ^ (n - m) ≠ 0 := by positivity
              have hkm_eq : (k : ℝ) = 2 ^ m := mul_right_cancel₀ hne (hk'.trans hpow_eq)
              rw [hkm_eq, div_self (by positivity)]
            rw [hr1]
            linarith [hD_le_one (v + x), show (0 : ℝ) ≤ 2 / 2 ^ n by positivity]
          · have hk₀_lt : k₀ < 2 ^ n := lt_of_le_of_ne hk₀_le hk₀_eq
            have hvx : v + x ∈ dyadicSet F U W n (k₀ + 1) :=
              add_dyadicSet_subset h0 hW_step n k₀ hk₀_lt (Set.add_mem_add hv hx_scale)
            have hmem : ((k₀ + 1 : ℕ) : ℝ) / 2 ^ n ∈ D (v + x) :=
              Set.mem_insert_of_mem _ ⟨n, k₀ + 1, hk₀_lt, hvx, rfl⟩
            have hle := csInf_le ⟨0, hD_nonneg (v + x)⟩ hmem
            have hratio : (k₀ : ℝ) / 2 ^ n = (k : ℝ) / 2 ^ m := by
              dsimp [k₀]
              rw [hpow_eq]
              push_cast
              have hne : (2 : ℝ) ^ (n - m) ≠ 0 := by positivity
              field_simp
            push_cast at hle
            linarith [show ((k₀ : ℝ) + 1) / 2 ^ n = (k₀ : ℝ) / 2 ^ n + 1 / 2 ^ n by ring,
              show (1 : ℝ) / 2 ^ n ≤ 2 / 2 ^ n by gcongr; norm_num]
        · have hnm : n ≤ m := Nat.le_of_not_le hmn
          let d := m - n
          let q := k / 2 ^ d
          have hpow_eq : (2 : ℝ) ^ m = 2 ^ n * 2 ^ d := by
            exact_mod_cast (by rw [← pow_add, Nat.add_sub_of_le hnm] : 2 ^ m = 2 ^ n * 2 ^ d)
          have hkr : (q : ℝ) / 2 ^ n ≤ (k : ℝ) / 2 ^ m := by
            have hmul : q * 2 ^ d ≤ k := Nat.div_mul_le_self k (2 ^ d)
            have hmulR : (q : ℝ) * 2 ^ d ≤ k := by exact_mod_cast hmul
            rw [hpow_eq, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [show (0 : ℝ) ≤ 2 ^ n by positivity]
          by_cases hq : q + 1 ≥ 2 ^ n
          · have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
            have hq1 : (1 : ℝ) ≤ ((q : ℝ) + 1) / (2 : ℝ) ^ n := by
              rw [one_le_div hpow_pos]
              exact_mod_cast hq
            have hq1_split : ((q : ℝ) + 1) / (2 : ℝ) ^ n =
              (q : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n := by
              ring
            have h12 : (1 : ℝ) / (2 : ℝ) ^ n ≤ 2 / (2 : ℝ) ^ n := by gcongr; norm_num
            have hle1 : (1 : ℝ) ≤ (k : ℝ) / 2 ^ m + 2 / 2 ^ n := by
              linarith [hq1, hq1_split, hkr, h12]
            exact (hD_le_one (v + x)).trans hle1
          · have hq_lt : q + 1 < 2 ^ n := Nat.lt_of_not_ge hq
            have hk_le_mul : k ≤ (q + 1) * 2 ^ d := by
              have hlt : k < (q + 1) * 2 ^ d := by
                have := Nat.lt_mul_div_succ k (by positivity : 0 < 2 ^ d)
                simpa [q, Nat.mul_comm] using this
              exact hlt.le
            have hmul_le_pow : (q + 1) * 2 ^ d ≤ 2 ^ m := by
              calc (q + 1) * 2 ^ d ≤ 2 ^ n * 2 ^ d := Nat.mul_le_mul_right _ hq_lt.le
                _ = 2 ^ m := by rw [← pow_add, Nat.add_sub_of_le hnm]
            have hx_mono : x ∈ dyadicSet F U W m ((q + 1) * 2 ^ d) :=
              dyadicSet_mono h0 hW0 hW_step hk_le_mul hmul_le_pow hxm
            have hx_n : x ∈ dyadicSet F U W n (q + 1) := by
              have heq := dyadicSet_scale F U W n d (q + 1)
              rw [Nat.add_sub_of_le hnm] at heq
              exact heq ▸ hx_mono
            have hvx : v + x ∈ dyadicSet F U W n (q + 2) :=
              add_dyadicSet_subset h0 hW_step n (q + 1) hq_lt (Set.add_mem_add hv hx_n)
            have hmem : ((q + 2 : ℕ) : ℝ) / 2 ^ n ∈ D (v + x) :=
              Set.mem_insert_of_mem _ ⟨n, q + 2, by omega, hvx, rfl⟩
            have hle := csInf_le ⟨0, hD_nonneg (v + x)⟩ hmem
            push_cast at hle
            linarith [show ((q : ℝ) + 2) / 2 ^ n = (q : ℝ) / 2 ^ n + 2 / 2 ^ n by ring]
    refine ⟨W n, (hW_open n).mem_nhds (hW0 n), fun g v hv ↦ ?_⟩
    have hv_neg : -v ∈ W n := by
      rw [← hW_symm n]
      exact Set.neg_mem_neg.mpr hv
    have h1 := hbound g v hv
    have h2 := hbound (v + g) (-v) hv_neg
    rw [neg_add_cancel_left] at h2
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · intro x hx
    ext
    have hmem : (0 : ℝ) ∈ D x := Set.mem_insert_of_mem _ ⟨0, 0, by norm_num, hx, by norm_num⟩
    exact le_antisymm (csInf_le ⟨0, hD_nonneg x⟩ hmem) (hD_zero_le x)
  · intro x hx
    ext
    have hD_eq : D x = {1} := by
      ext r
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨n, k, hk, hxk, rfl⟩)
        · exact Set.mem_singleton _
        · exfalso
          have hsub : dyadicSet F U W n k ⊆ U := by
            have := dyadicSet_mono h0 hW0 hW_step hk (le_refl (2 ^ n))
            rwa [dyadicSet_two_pow] at this
          exact hx (hsub hxk)
      · rintro rfl
        exact Set.mem_insert _ _
    change sInf (D x) = 1
    rw [hD_eq, csInf_singleton]

end StrongInclusion

/-! ### Section 2: Regular Ultrafilters -/

section RegularUltrafilterDef

/-- A *regular ultrafilter* on a topological additive group $G$ is a collection of nonempty open
subsets of $G$ satisfying the strong-inclusion dichotomy ($F \Subset U \implies U \in \mathcal{F}$
or $F^c \in \mathcal{F}$) and the strong-inclusion filter-basis refinement property. -/
@[ext]
structure RegularUltrafilter (G : Type u) [AddGroup G] [TopologicalSpace G] where
  /-- The underlying family of nonempty open subsets of $G$. -/
  sets : Set (Set G)
  /-- Every member of a regular ultrafilter is open and nonempty. -/
  forall_isOpen : ∀ U ∈ sets, IsOpen U ∧ U.Nonempty
  /-- Strong-inclusion dichotomy: if $F \Subset U$, then $U \in \mathcal{F}$ or
  $F^c \in \mathcal{F}$. -/
  mem_or_compl_mem : ∀ {F U : Set G}, StrongInclusion F U → U ∈ sets ∨ Fᶜ ∈ sets
  /-- Every pair of members admits a member whose closure is strongly included in their
  intersection. -/
  exists_closure_strongInclusion : ∀ {U₁ U₂ : Set G}, U₁ ∈ sets → U₂ ∈ sets →
    ∃ U ∈ sets, StrongInclusion (closure U) (U₁ ∩ U₂)

namespace RegularUltrafilter

section Basic

variable {G : Type u} [AddGroup G] [TopologicalSpace G]

/-- `Set.univ` belongs to every regular ultrafilter. -/
theorem univ_mem (F : RegularUltrafilter G) : Set.univ ∈ F.sets := by
  rcases F.mem_or_compl_mem (StrongInclusion.empty_left isOpen_univ) with h | h
  · exact h
  · simpa using h

/-- Open supersets of members of a regular ultrafilter remain in the regular ultrafilter. -/
theorem mem_of_subset {F : RegularUltrafilter G} {U W : Set G} (hU : U ∈ F.sets)
    (hW : IsOpen W) (hUW : U ⊆ W) : W ∈ F.sets := by
  obtain ⟨U₀, hU₀, hSI₀⟩ := F.exists_closure_strongInclusion hU hU
  have hSIW : StrongInclusion (closure U₀) W :=
    hSI₀.mono hSI₀.isClosed hW (Subset.rfl) (Set.inter_subset_left.trans hUW)
  rcases F.mem_or_compl_mem hSIW with h | h
  · exact h
  · exfalso
    obtain ⟨U₁, hU₁, hSI₁⟩ := F.exists_closure_strongInclusion hU₀ h
    have hsub : U₁ ⊆ U₀ ∩ (closure U₀)ᶜ := subset_closure.trans hSI₁.subset
    obtain ⟨x, hx⟩ := (F.forall_isOpen U₁ hU₁).2
    exact (hsub hx).2 (subset_closure (hsub hx).1)

/-- Regular ultrafilters are closed under binary intersection. -/
theorem inter_mem {F : RegularUltrafilter G} {U₁ U₂ : Set G}
    (h₁ : U₁ ∈ F.sets) (h₂ : U₂ ∈ F.sets) : U₁ ∩ U₂ ∈ F.sets := by
  obtain ⟨U, hU, hSI⟩ := F.exists_closure_strongInclusion h₁ h₂
  have hopen : IsOpen (U₁ ∩ U₂) :=
    (F.forall_isOpen U₁ h₁).1.inter (F.forall_isOpen U₂ h₂).1
  exact mem_of_subset hU hopen (subset_closure.trans hSI.subset)

/-- Any two members of a regular ultrafilter have nonempty intersection. -/
theorem nonempty_inter {F : RegularUltrafilter G} {U₁ U₂ : Set G}
    (h₁ : U₁ ∈ F.sets) (h₂ : U₂ ∈ F.sets) : (U₁ ∩ U₂).Nonempty :=
  (F.forall_isOpen _ (inter_mem h₁ h₂)).2

/-- Any finite family of members of a regular ultrafilter admits a member contained in their
intersection. -/
theorem exists_mem_subset_biInter {F : RegularUltrafilter G} {ι : Type*} {s : Set ι}
    (hs : s.Finite) {U : ι → Set G} (hU : ∀ i ∈ s, U i ∈ F.sets) :
    ∃ V ∈ F.sets, V ⊆ ⋂ i ∈ s, U i := by
  classical
  let fs₀ := hs.toFinset
  suffices h : ∀ (fs : Finset ι), (∀ i ∈ fs, U i ∈ F.sets) →
      ∃ V ∈ F.sets, V ⊆ ⋂ i ∈ fs, U i by
    obtain ⟨V, hV, hVsub⟩ := h fs₀ fun i hi ↦ hU i (hs.mem_toFinset.mp hi)
    refine ⟨V, hV, hVsub.trans fun x hx ↦ ?_⟩
    simp only [Set.mem_iInter]
    intro i hi
    exact Set.mem_iInter₂.mp hx i (hs.mem_toFinset.mpr hi)
  intro fs
  induction fs using Finset.induction_on with
  | empty => intro _; exact ⟨Set.univ, F.univ_mem, by simp⟩
  | @insert a t ha ih =>
    intro hfs
    have ha' : U a ∈ F.sets := hfs a (Finset.mem_insert_self a t)
    obtain ⟨V, hV, hVsub⟩ := ih fun i hi ↦ hfs i (Finset.mem_insert_of_mem hi)
    refine ⟨U a ∩ V, inter_mem ha' hV, ?_⟩
    simp only [Finset.mem_insert, Set.iInter_iInter_eq_or_left]
    exact Set.inter_subset_inter_right _ hVsub

/-- Distinct regular ultrafilters admit disjoint open members. -/
theorem exists_disjoint_of_ne {F₁ F₂ : RegularUltrafilter G} (h : F₁ ≠ F₂) :
    ∃ U₁ ∈ F₁.sets, ∃ U₂ ∈ F₂.sets, Disjoint U₁ U₂ := by
  have hsets : F₁.sets ≠ F₂.sets := fun heq ↦ h (RegularUltrafilter.ext heq)
  by_cases hsub : ∃ U ∈ F₁.sets, U ∉ F₂.sets
  · obtain ⟨U, hU₁, hU₂⟩ := hsub
    obtain ⟨V, hV₁, hSI⟩ := F₁.exists_closure_strongInclusion hU₁ hU₁
    have hV_disj : Disjoint V (closure V)ᶜ :=
      disjoint_compl_right.mono_left subset_closure
    have hUo : IsOpen U := (F₁.forall_isOpen U hU₁).1
    rcases F₂.mem_or_compl_mem (hSI.mono hSI.isClosed hUo Subset.rfl
        Set.inter_subset_left) with hU' | hVc
    · exact absurd hU' hU₂
    · exact ⟨V, hV₁, (closure V)ᶜ, hVc, hV_disj⟩
  · push Not at hsub
    have hsub₂ : ∃ U ∈ F₂.sets, U ∉ F₁.sets := by
      by_contra h2
      push Not at h2
      exact hsets (Set.Subset.antisymm hsub h2)
    obtain ⟨U, hU₂, hU₁⟩ := hsub₂
    obtain ⟨V, hV₂, hSI⟩ := F₂.exists_closure_strongInclusion hU₂ hU₂
    have hV_disj : Disjoint (closure V)ᶜ V :=
      disjoint_compl_left.mono_right subset_closure
    have hUo : IsOpen U := (F₂.forall_isOpen U hU₂).1
    rcases F₁.mem_or_compl_mem (hSI.mono hSI.isClosed hUo Subset.rfl
        Set.inter_subset_left) with hU' | hVc
    · exact absurd hU' hU₁
    · exact ⟨(closure V)ᶜ, hVc, V, hV₂, hV_disj⟩

/-- Distinct regular ultrafilters admit members $U_1 \in \mathcal{F}_1$, $W_1 \in \mathcal{F}_1$,
and $U_2 \in \mathcal{F}_2$ such that $\overline{U_1} \Subset W_1$ and $W_1 \cap U_2 =
  \emptyset$. -/
theorem exists_closure_strongInclusion_disjoint_of_ne {F₁ F₂ : RegularUltrafilter G} (h : F₁ ≠ F₂) :
    ∃ U₁ ∈ F₁.sets, ∃ W₁ ∈ F₁.sets, ∃ U₂ ∈ F₂.sets,
      StrongInclusion (closure U₁) W₁ ∧ Disjoint W₁ U₂ := by
  obtain ⟨W₁, hW₁, U₂, hU₂, hdisj⟩ := exists_disjoint_of_ne h
  obtain ⟨U₁, hU₁, hSI⟩ := F₁.exists_closure_strongInclusion hW₁ hW₁
  exact ⟨U₁, hU₁, W₁, hW₁, U₂, hU₂,
    hSI.mono hSI.isClosed (F₁.forall_isOpen W₁ hW₁).1 Subset.rfl Set.inter_subset_left, hdisj⟩

end Basic

section PrincipalAndAction

variable {G : Type u} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]

/-- The principal regular ultrafilter at $g \in G$, consisting of all open neighborhoods of $g$. -/
@[expose]
def principal (g : G) : RegularUltrafilter G where
  sets := {U : Set G | IsOpen U ∧ g ∈ U}
  forall_isOpen _ h := ⟨h.1, ⟨g, h.2⟩⟩
  mem_or_compl_mem {F U} hSI := by
    by_cases hg : g ∈ U
    · exact Or.inl ⟨hSI.isOpen, hg⟩
    · exact Or.inr ⟨hSI.isClosed.isOpen_compl, fun hgF ↦ hg (hSI.subset hgF)⟩
  exists_closure_strongInclusion {U₁ U₂} h₁ h₂ := by
    have hU₁₂ : IsOpen (U₁ ∩ U₂) := h₁.1.inter h₂.1
    have hg : g ∈ U₁ ∩ U₂ := ⟨h₁.2, h₂.2⟩
    let N : Set G := (fun v : G ↦ v + g) ⁻¹' (U₁ ∩ U₂)
    have hNo : IsOpen N := hU₁₂.preimage (continuous_id.add continuous_const)
    have hN0 : (0 : G) ∈ N := by simpa [N] using hg
    obtain ⟨V₂, hV₂o, hV₂0, _, hV₂⟩ := exists_symmetric_open_add_subset hNo hN0
    obtain ⟨V₃, hV₃o, hV₃0, _, hV₃⟩ := exists_symmetric_open_add_subset hV₂o hV₂0
    let U : Set G := (fun x : G ↦ x - g) ⁻¹' V₃
    have hUo : IsOpen U := hV₃o.preimage (continuous_id.sub continuous_const)
    have hgU : g ∈ U := by simpa [U] using hV₃0
    refine ⟨U, ⟨hUo, hgU⟩, isClosed_closure, hU₁₂, V₃, hV₃o, hV₃0, ?_⟩
    rintro z ⟨v₃, hv₃, y, hycl, rfl⟩
    have hnhds : (fun w : G ↦ y - w) ⁻¹' V₃ ∈ 𝓝 y :=
      (hV₃o.preimage (continuous_const.sub continuous_id)).mem_nhds (by simpa using hV₃0)
    obtain ⟨u, hyu, huU⟩ := mem_closure_iff_nhds.mp hycl _ hnhds
    have hyu' : y - u ∈ V₃ := hyu
    have hu' : u - g ∈ V₃ := huU
    have hV₃_sub_V₂ : V₃ ⊆ V₂ := fun w hw ↦ by
      have := hV₃ (Set.add_mem_add hV₃0 hw)
      simpa using this
    have hv₃_add : v₃ + (y - u) ∈ V₂ := hV₃ (Set.add_mem_add hv₃ hyu')
    have hu_V₂ : u - g ∈ V₂ := hV₃_sub_V₂ hu'
    have hsum : (v₃ + (y - u)) + (u - g) ∈ N := hV₂ (Set.add_mem_add hv₃_add hu_V₂)
    have heq : (v₃ + (y - u)) + (u - g) + g = v₃ + y := by
      simp [sub_eq_add_neg, add_assoc]
    change (v₃ + (y - u)) + (u - g) + g ∈ U₁ ∩ U₂ at hsum
    rwa [heq] at hsum

/-- Membership characterization for principal regular ultrafilters. -/
@[simp]
theorem mem_principal_iff (g : G) (U : Set G) :
    U ∈ (principal g).sets ↔ IsOpen U ∧ g ∈ U := Iff.rfl

/-- Left translation of a regular ultrafilter by $g \in G$:
$U \in (g \cdot \mathcal{F}) \iff (-g + U) \in \mathcal{F}$. -/
@[expose]
def leftTranslate (g : G) (F : RegularUltrafilter G) : RegularUltrafilter G where
  sets := {U : Set G | -g +ᵥ U ∈ F.sets}
  forall_isOpen U hU := by
    obtain ⟨hopen, x, hx⟩ := F.forall_isOpen (-g +ᵥ U) hU
    refine ⟨?_, g + x, ?_⟩
    · have heq : U = (Homeomorph.addLeft (-g)) ⁻¹' (-g +ᵥ U) := by
        ext y
        simp only [Set.mem_preimage, Homeomorph.coe_addLeft, Set.mem_vadd_set, vadd_eq_add]
        constructor
        · intro hy
          exact ⟨y, hy, rfl⟩
        · rintro ⟨u, hu, heq⟩
          rwa [← add_left_cancel heq]
      rw [heq]
      exact hopen.preimage (Homeomorph.addLeft (-g)).continuous
    · obtain ⟨u, hu, hux⟩ := hx
      have : u = g + x := by
        dsimp only at hux
        rw [vadd_eq_add] at hux
        rw [← hux, add_neg_cancel_left]
      rwa [← this]
  mem_or_compl_mem {F₀ U₀} hSI := by
    have hSI' : StrongInclusion (-g +ᵥ F₀) (-g +ᵥ U₀) := hSI.leftTranslate (-g)
    rcases F.mem_or_compl_mem hSI' with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      have heq : -g +ᵥ F₀ᶜ = (-g +ᵥ F₀)ᶜ := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_vadd_set, vadd_eq_add]
        constructor
        · rintro ⟨y, hy, rfl⟩ ⟨z, hz, heqz⟩
          have : y = z := add_left_cancel heqz.symm
          exact hy (this ▸ hz)
        · intro hne
          refine ⟨g + x, ?_, by simp⟩
          intro hmem
          exact hne ⟨g + x, hmem, by simp⟩
      change -g +ᵥ F₀ᶜ ∈ F.sets
      rw [heq]
      exact h
  exists_closure_strongInclusion {U₁ U₂} h₁ h₂ := by
    obtain ⟨V, hV, hSI⟩ := F.exists_closure_strongInclusion h₁ h₂
    refine ⟨g +ᵥ V, ?_, ?_⟩
    · change -g +ᵥ (g +ᵥ V) ∈ F.sets
      have heq : -g +ᵥ (g +ᵥ V) = V := by
        ext x
        simp only [Set.mem_vadd_set, vadd_eq_add]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          simpa using hy
        · intro hx
          exact ⟨g + x, ⟨x, hx, rfl⟩, by simp⟩
      rwa [heq]
    · have hcl : closure (g +ᵥ V) = g +ᵥ closure V :=
        ((Homeomorph.addLeft g).image_closure V).symm
      have hinter : g +ᵥ ((-g +ᵥ U₁) ∩ (-g +ᵥ U₂)) = U₁ ∩ U₂ := by
        ext x
        simp only [Set.mem_vadd_set, Set.mem_inter_iff, vadd_eq_add]
        constructor
        · rintro ⟨y, ⟨⟨u₁, hu₁, heq₁⟩, ⟨u₂, hu₂, heq₂⟩⟩, rfl⟩
          have h1 : g + y = u₁ := by rw [← heq₁, add_neg_cancel_left]
          have h2 : g + y = u₂ := by rw [← heq₂, add_neg_cancel_left]
          exact ⟨h1.symm ▸ hu₁, h2.symm ▸ hu₂⟩
        · rintro ⟨hx₁, hx₂⟩
          exact ⟨-g + x, ⟨⟨x, hx₁, rfl⟩, ⟨x, hx₂, rfl⟩⟩, by simp⟩
      rw [hcl, ← hinter]
      exact hSI.leftTranslate g

/-- Membership characterization for left-translated regular ultrafilters. -/
@[simp]
theorem mem_leftTranslate_iff (g : G) (F : RegularUltrafilter G) (U : Set G) :
    U ∈ (leftTranslate g F).sets ↔ -g +ᵥ U ∈ F.sets := Iff.rfl

/-- Left translation by $0$ acts as the identity on regular ultrafilters. -/
@[simp]
theorem leftTranslate_zero (F : RegularUltrafilter G) : leftTranslate (0 : G) F = F := by
  ext U
  simp

/-- Left translation is associative with respect to group addition. -/
@[simp]
theorem leftTranslate_add (g₁ g₂ : G) (F : RegularUltrafilter G) :
    leftTranslate (g₁ + g₂) F = leftTranslate g₁ (leftTranslate g₂ F) := by
  ext U
  simp only [mem_leftTranslate_iff]
  have heq : -(g₁ + g₂) +ᵥ U = -g₂ +ᵥ (-g₁ +ᵥ U) := by
    ext x
    simp only [Set.mem_vadd_set, vadd_eq_add, neg_add_rev]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨-g₁ + u, ⟨u, hu, rfl⟩, by rw [add_assoc]⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, by rw [add_assoc]⟩
  rw [heq]

/-- Left translation sends `principal h` to `principal (g + h)`. -/
@[simp]
theorem leftTranslate_principal (g h : G) :
    leftTranslate g (principal h) = principal (g + h) := by
  ext U
  simp only [mem_leftTranslate_iff, mem_principal_iff]
  constructor
  · rintro ⟨hopen, ⟨u, hu, heq⟩⟩
    have hgu : u = g + h := by
      dsimp only at heq
      rw [vadd_eq_add] at heq
      rw [← heq, add_neg_cancel_left]
    refine ⟨?_, hgu ▸ hu⟩
    have heqU : U = (Homeomorph.addLeft (-g)) ⁻¹' (-g +ᵥ U) := by
      ext y
      simp only [Set.mem_preimage, Homeomorph.coe_addLeft, Set.mem_vadd_set, vadd_eq_add]
      constructor
      · intro hy
        exact ⟨y, hy, rfl⟩
      · rintro ⟨z, hz, hzy⟩
        rwa [← add_left_cancel hzy]
    rw [heqU]
    exact hopen.preimage (Homeomorph.addLeft (-g)).continuous
  · rintro ⟨hopen, hgh⟩
    refine ⟨(Homeomorph.addLeft (-g)).isOpen_image.mpr hopen, g + h, hgh, by simp⟩

end PrincipalAndAction

/-! ### Section 3: Topology, Action, and Universal Ambit Structure -/

section TopologyAndUniversalAmbit

/-- The basic open set $\widehat{U} = \{\mathcal{F} \mid U \in \mathcal{F}\}$ determined by a
subset $U \subseteq G$. -/
@[expose]
def basicOpen {G : Type u} [AddGroup G] [TopologicalSpace G] (U : Set G) :
    Set (RegularUltrafilter G) :=
  {F | U ∈ F.sets}

/-- Membership characterization for `basicOpen`. -/
@[simp]
theorem mem_basicOpen_iff {G : Type u} [AddGroup G] [TopologicalSpace G]
    (U : Set G) (F : RegularUltrafilter G) :
    F ∈ basicOpen U ↔ U ∈ F.sets := Iff.rfl

/-- The topology on `RegularUltrafilter G`, generated by `basicOpen U` for nonempty open
subsets $U \subseteq G$. -/
instance instTopologicalSpace (G : Type u) [AddGroup G] [TopologicalSpace G] :
    TopologicalSpace (RegularUltrafilter G) :=
  TopologicalSpace.generateFrom
    {S : Set (RegularUltrafilter G) | ∃ U : Set G, IsOpen U ∧ U.Nonempty ∧ S = basicOpen U}

/-- Every `basicOpen U` for an open subset $U \subseteq G$ is open in `RegularUltrafilter G`. -/
theorem isOpen_basicOpen {G : Type u} [AddGroup G] [TopologicalSpace G] {U : Set G}
    (hU : IsOpen U) : IsOpen (basicOpen U) := by
  by_cases hne : U.Nonempty
  · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, hU, hne, rfl⟩
  · have hUempty : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hbot : basicOpen (G := G) U = ∅ := by
      ext F
      simp only [mem_basicOpen_iff, Set.mem_empty_iff_false, iff_false, hUempty]
      intro hmem
      exact (F.forall_isOpen ∅ hmem).2.ne_empty rfl
    rw [hbot]
    exact isOpen_empty

/-- The sets `basicOpen U` ($U$ open nonempty) form a topological basis for
`RegularUltrafilter G`. -/
theorem isTopologicalBasis_basicOpen (G : Type u) [AddGroup G] [TopologicalSpace G] :
    TopologicalSpace.IsTopologicalBasis
      {S : Set (RegularUltrafilter G) | ∃ U : Set G, IsOpen U ∧ U.Nonempty ∧ S = basicOpen U} := by
  have hsub := TopologicalSpace.isTopologicalBasis_of_subbasis (t := instTopologicalSpace G) rfl
  refine hsub.isTopologicalBasis_of_exists_subset ?_ ?_
  · rintro S ⟨U, hU, _, rfl⟩
    exact isOpen_basicOpen hU
  · rintro _ ⟨f, ⟨hf_fin, hf_sub⟩, rfl⟩ F hF
    have hmem : ∀ S ∈ f, ∃ U : Set G, IsOpen U ∧ U.Nonempty ∧ S = basicOpen U :=
      fun S hS ↦ hf_sub hS
    choose U hU using hmem
    let V : Set G := ⋂ S : f, U S.val S.property
    have hf_fintype : Finite f := hf_fin.to_subtype
    have hV_mem : V ∈ F.sets := by
      have hU_mem : ∀ S (hS : S ∈ f), U S hS ∈ F.sets := by
        intro S hS
        have hFS : F ∈ S := hF S hS
        rw [(hU S hS).2.2, mem_basicOpen_iff] at hFS
        exact hFS
      let s : Set {S : Set (RegularUltrafilter G) // S ∈ f} := Set.univ
      have hs : s.Finite := Set.finite_univ
      obtain ⟨W, hW, hWsub⟩ := F.exists_mem_subset_biInter hs
        (U := fun S : {S // S ∈ f} ↦ U S.val S.property) (fun S _ ↦ hU_mem S.val S.property)
      have hVopen : IsOpen V := isOpen_iInter_of_finite fun S ↦ (hU S.val S.property).1
      have hWV : W ⊆ V := by
        intro x hx
        simp only [V, Set.mem_iInter]
        intro S
        exact (Set.mem_iInter₂.mp (hWsub hx)) S (Set.mem_univ S)
      exact F.mem_of_subset hW hVopen hWV
    obtain ⟨hVo, hVne⟩ := F.forall_isOpen V hV_mem
    refine ⟨basicOpen V, ⟨V, hVo, hVne, rfl⟩, hV_mem, ?_⟩
    intro F' hF' S hS
    have hVS : V ⊆ U S hS := Set.iInter_subset (fun T : f ↦ U T.val T.property) ⟨S, hS⟩
    rw [(hU S hS).2.2, mem_basicOpen_iff]
    exact F'.mem_of_subset hF' (hU S hS).1 hVS

/-- `RegularUltrafilter G` is Hausdorff. -/
instance instT2Space (G : Type u) [AddGroup G] [TopologicalSpace G] :
    T2Space (RegularUltrafilter G) where
  t2 F₁ F₂ hne := by
    obtain ⟨U₁, hU₁, U₂, hU₂, hdisj⟩ := RegularUltrafilter.exists_disjoint_of_ne hne
    refine ⟨basicOpen U₁, basicOpen U₂,
      isOpen_basicOpen (F₁.forall_isOpen U₁ hU₁).1,
      isOpen_basicOpen (F₂.forall_isOpen U₂ hU₂).1,
      hU₁, hU₂, ?_⟩
    rw [Set.disjoint_iff]
    rintro F ⟨hF₁, hF₂⟩
    obtain ⟨x, hx₁, hx₂⟩ := F.nonempty_inter hF₁ hF₂
    exact Set.disjoint_left.mp hdisj hx₁ hx₂

/-- `RegularUltrafilter G` is nonempty (inhabited by `principal 0`). -/
instance instNonempty (G : Type u) [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] :
    Nonempty (RegularUltrafilter G) :=
  ⟨principal (0 : G)⟩

/-- Left translation defines an additive group action of $G$ on `RegularUltrafilter G`. -/
instance instAddAction (G : Type u) [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] :
    AddAction G (RegularUltrafilter G) where
  vadd := leftTranslate
  zero_vadd := leftTranslate_zero
  add_vadd := leftTranslate_add

private abbrev RUCFun (G : Type u) [AddGroup G] [TopologicalSpace G] : Type u :=
  {f : G → unitInterval // RightUniformCont G f}

/-- Evaluation of a function $f : G \to [0, 1]$ along a regular ultrafilter $\mathcal{F}$, defined
as $\inf\{\, b \in \mathbb{R} \mid \{g \in G \mid f(g) < b\} \in \mathcal{F} \,\}$. -/
noncomputable def evalRuc {G : Type u} [AddGroup G] [TopologicalSpace G]
    (F : RegularUltrafilter G) (f : G → unitInterval) : unitInterval :=
  let S : Set ℝ := {b : ℝ | {g : G | (f g : ℝ) < b} ∈ F.sets}
  have hS_ne : S.Nonempty := ⟨2, by
    have heq : {g : G | (f g : ℝ) < 2} = Set.univ := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact lt_of_le_of_lt (f g).property.2 (by norm_num)
    change {g : G | (f g : ℝ) < 2} ∈ F.sets
    rw [heq]
    exact F.univ_mem⟩
  have hS_nonneg : ∀ b ∈ S, (0 : ℝ) ≤ b := by
    intro b hb
    obtain ⟨g, hg⟩ := (F.forall_isOpen _ hb).2
    exact (f g).property.1.trans (le_of_lt hg)
  have hS_le_one : sInf S ≤ 1 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have heq : {g : G | (f g : ℝ) < 1 + ε} = Set.univ := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      linarith [(f g).property.2]
    have hmem : 1 + ε ∈ S := by
      change {g : G | (f g : ℝ) < 1 + ε} ∈ F.sets
      rw [heq]
      exact F.univ_mem
    exact csInf_le ⟨0, hS_nonneg⟩ hmem
  ⟨sInf S, le_csInf hS_ne hS_nonneg, hS_le_one⟩

/-- For any right uniformly continuous $f : G \to [0, 1]$ and $\varepsilon > 0$, the open band
$\{g \in G \mid \mathrm{dist}(f(g), \mathrm{eval}(\mathcal{F}, f)) < \varepsilon\}$ belongs to
$\mathcal{F}$. -/
theorem band_mem_of_evalRuc {G : Type u} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (F : RegularUltrafilter G) {f : G → unitInterval}
    (hf : RightUniformCont G f) {ε : ℝ} (hε : 0 < ε) :
    {g : G | dist (f g) (evalRuc F f) < ε} ∈ F.sets := by
  let S : Set ℝ := {b : ℝ | {g : G | (f g : ℝ) < b} ∈ F.sets}
  let c : ℝ := (evalRuc F f : ℝ)
  have hfcont : Continuous (fun g : G ↦ (f g : ℝ)) := continuous_subtypeVal.comp hf.continuous
  have hS_ne : S.Nonempty := ⟨2, by
    have heq : {g : G | (f g : ℝ) < 2} = Set.univ := by
      ext g; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact lt_of_le_of_lt (f g).property.2 (by norm_num)
    change {g : G | (f g : ℝ) < 2} ∈ F.sets; rw [heq]; exact F.univ_mem⟩
  have hS_bdd : BddBelow S := ⟨0, fun b hb ↦ by
    obtain ⟨g, hg⟩ := (F.forall_isOpen _ hb).2
    exact (f g).property.1.trans (le_of_lt hg)⟩
  have hupper : {g : G | (f g : ℝ) < c + ε} ∈ F.sets := by
    obtain ⟨b, hbS, hblt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right c hε)
    exact F.mem_of_subset hbS (isOpen_Iio.preimage hfcont) fun g hg ↦ lt_trans hg hblt
  have hlower : {g : G | c - ε < (f g : ℝ)} ∈ F.sets := by
    have hSI := strongInclusion_le_lt_of_rightUniformCont hf
      (show c - ε < c - ε / 2 by linarith)
    rcases F.mem_or_compl_mem hSI with hlt | hcompl
    · exfalso
      have hle : c ≤ c - ε / 2 := csInf_le hS_bdd hlt
      linarith
    · have heq : ({g : G | (f g : ℝ) ≤ c - ε})ᶜ = {g : G | c - ε < (f g : ℝ)} := by
        ext g
        simp
      rwa [← heq]
  have hinter : {g : G | (f g : ℝ) < c + ε} ∩ {g : G | c - ε < (f g : ℝ)} ∈ F.sets :=
    F.inter_mem hupper hlower
  have heq : {g : G | (f g : ℝ) < c + ε} ∩ {g : G | c - ε < (f g : ℝ)} =
      {g : G | dist (f g) (evalRuc F f) < ε} := by
    ext g
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Subtype.dist_eq, Real.dist_eq, abs_lt, c]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rwa [← heq]

/-- The canonical map from `RegularUltrafilter G` to `UniversalAmbit G`, sending $\mathcal{F}$ to
the evaluation functional $f \mapsto \mathrm{eval}(\mathcal{F}, f)$. -/
noncomputable def toUniversalAmbit (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (F : RegularUltrafilter G) : UniversalAmbit G where
  val f := evalRuc F f.val
  property := by
    rw [mem_closure_iff]
    intro O hOo hyO
    rw [isOpen_pi_iff] at hOo
    obtain ⟨s, U, hU, hsU⟩ := hOo _ hyO
    have hball : ∀ f : RUCFun G, f ∈ s →
        ∃ ε > (0 : ℝ), Metric.ball (evalRuc F f.val) ε ⊆ U f :=
      fun f hf ↦ Metric.isOpen_iff.mp (hU f hf).1 (evalRuc F f.val) (hU f hf).2
    choose ε hεpos hεball using hball
    have hmem : ∀ f : {f : RUCFun G // f ∈ s},
        {g : G | dist (f.val.val g) (evalRuc F f.val.val) < ε f.val f.property} ∈ F.sets :=
      fun f ↦ band_mem_of_evalRuc F f.val.property (hεpos f.val f.property)
    obtain ⟨V, hV, hVsub⟩ := F.exists_mem_subset_biInter Set.finite_univ
      (fun f _ ↦ hmem f)
    obtain ⟨g₀, hg₀⟩ := (F.forall_isOpen V hV).2
    refine ⟨fun f ↦ f.val g₀, hsU ?_, ⟨g₀, rfl⟩⟩
    intro f hf
    have hg₀_mem := (Set.mem_iInter₂.mp (hVsub hg₀)) ⟨f, hf⟩ (Set.mem_univ _)
    exact hεball f hf (Metric.mem_ball.mpr hg₀_mem)

/-- The map `toUniversalAmbit` sends `principal g` to `universalAmbitUnit G g`. -/
@[simp]
theorem toUniversalAmbit_principal (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (g : G) :
    toUniversalAmbit G (principal g) = universalAmbitUnit G g := by
  ext f
  change (evalRuc (principal g) f.val : ℝ) = (f.val g : ℝ)
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  have hband := band_mem_of_evalRuc (principal g) f.property hε
  rw [mem_principal_iff] at hband
  rw [dist_comm]
  exact le_of_lt (Subtype.dist_eq (f.val g) (evalRuc (principal g) f.val) ▸ hband.2)

/-- The map `toUniversalAmbit` intertwines `leftTranslate` with the $G$-action on
`UniversalAmbit G`. -/
@[simp]
theorem toUniversalAmbit_leftTranslate (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (g : G) (F : RegularUltrafilter G) :
    toUniversalAmbit G (leftTranslate g F) = g +ᵥ toUniversalAmbit G F := by
  ext f
  change (evalRuc (leftTranslate g F) f.val : ℝ) =
    (evalRuc F (fun x ↦ f.val (g + x)) : ℝ)
  congr 1
  dsimp [evalRuc]
  congr 2
  ext b
  simp only [Set.mem_ofPred_eq, mem_leftTranslate_iff]
  have heq : -g +ᵥ {x : G | (f.val x : ℝ) < b} = {x : G | (f.val (g + x) : ℝ) < b} := by
    ext x
    simp only [Set.mem_vadd_set, Set.mem_ofPred_eq, vadd_eq_add]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨g + x, hx, by simp⟩
  rw [heq]

/-- `toUniversalAmbit` is injective. -/
theorem toUniversalAmbit_injective (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] : Function.Injective (toUniversalAmbit G) := by
  intro F₁ F₂ heq
  by_contra hne
  obtain ⟨U₁, hU₁, W₁, hW₁, U₂, hU₂, hSI, hdisj⟩ :=
    exists_closure_strongInclusion_disjoint_of_ne hne
  obtain ⟨f, hf, hf0, hf1⟩ := exists_rightUniformCont_of_strongInclusion hSI
  have h1 : (evalRuc F₁ f : ℝ) < 1 / 2 := by
    have hband := band_mem_of_evalRuc F₁ hf (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨g, hgU, hgB⟩ := F₁.nonempty_inter hU₁ hband
    have hfg : (f g : ℝ) = 0 := congr_arg Subtype.val (hf0 g (subset_closure hgU))
    have hgB' : dist (f g : ℝ) (evalRuc F₁ f : ℝ) < 1 / 2 := Subtype.dist_eq (f g) _ ▸ hgB
    rw [hfg, Real.dist_eq, abs_lt] at hgB'
    linarith
  have h2 : (1 / 2 : ℝ) < (evalRuc F₂ f : ℝ) := by
    have hband := band_mem_of_evalRuc F₂ hf (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨g, hgU, hgB⟩ := F₂.nonempty_inter hU₂ hband
    have hgW : g ∈ W₁ᶜ := Set.disjoint_right.mp hdisj hgU
    have hfg : (f g : ℝ) = 1 := congr_arg Subtype.val (hf1 g hgW)
    have hgB' : dist (f g : ℝ) (evalRuc F₂ f : ℝ) < 1 / 2 := Subtype.dist_eq (f g) _ ▸ hgB
    rw [hfg, Real.dist_eq, abs_lt] at hgB'
    linarith
  have hval : (evalRuc F₁ f : ℝ) = (evalRuc F₂ f : ℝ) := by
    have := congr_fun (congr_arg UniversalAmbit.val heq) ⟨f, hf⟩
    exact congr_arg Subtype.val this
  linarith

/-- `toUniversalAmbit` is continuous. -/
theorem continuous_toUniversalAmbit (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] : Continuous (toUniversalAmbit G) := by
  rw [continuous_induced_rng, continuous_pi_iff]
  intro f
  rw [continuous_iff_continuousAt]
  intro F₀
  rw [ContinuousAt, Metric.nhds_basis_ball.tendsto_right_iff]
  intro ε hε
  let B : Set G := {g : G | dist (f.val g) (evalRuc F₀ f.val) < ε / 2}
  have hB : B ∈ F₀.sets := band_mem_of_evalRuc F₀ f.property (half_pos hε)
  have hopen : IsOpen (basicOpen B) := isOpen_basicOpen (F₀.forall_isOpen B hB).1
  filter_upwards [hopen.mem_nhds hB] with F hFB
  have hBF : B ∈ F.sets := hFB
  have hB' : {g : G | dist (f.val g) (evalRuc F f.val) < ε / 2} ∈ F.sets :=
    band_mem_of_evalRuc F f.property (half_pos hε)
  obtain ⟨g, hgB, hgB'⟩ := F.nonempty_inter hBF hB'
  simp only [Metric.mem_ball, Function.comp_apply]
  change dist (evalRuc F f.val) (evalRuc F₀ f.val) < ε
  calc dist (evalRuc F f.val) (evalRuc F₀ f.val)
      ≤ dist (evalRuc F f.val) (f.val g) + dist (f.val g) (evalRuc F₀ f.val) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
      rw [dist_comm (evalRuc F f.val) (f.val g)]
      exact add_lt_add hgB' hgB
    _ = ε := add_halves ε

private lemma rightUniformCont_comp {G : Type*} [AddGroup G] [TopologicalSpace G]
    {φ : unitInterval → unitInterval} (hφ : Continuous φ) {f : G → unitInterval}
    (hf : RightUniformCont G f) : RightUniformCont G (φ ∘ f) := by
  have hunif : UniformContinuous φ := CompactSpace.uniformContinuous_of_continuous hφ
  intro ε hε
  rw [Metric.uniformContinuous_iff] at hunif
  obtain ⟨δ, hδpos, hδ⟩ := hunif ε hε
  obtain ⟨V, hVnhds, hV⟩ := hf δ hδpos
  exact ⟨V, hVnhds, fun g v hv ↦ hδ (hV g v hv)⟩

private lemma rightUniformCont_max {G : Type*} [AddGroup G] [TopologicalSpace G]
    {f₁ f₂ : G → unitInterval} (hf₁ : RightUniformCont G f₁) (hf₂ : RightUniformCont G f₂) :
    RightUniformCont G (fun g ↦ max (f₁ g) (f₂ g)) := by
  intro ε hε
  obtain ⟨V₁, hV₁, hf₁V⟩ := hf₁ ε hε
  obtain ⟨V₂, hV₂, hf₂V⟩ := hf₂ ε hε
  refine ⟨V₁ ∩ V₂, Filter.inter_mem hV₁ hV₂, fun g v hv ↦ ?_⟩
  have h1 := hf₁V g v hv.1
  have h2 := hf₂V g v hv.2
  rw [Subtype.dist_eq, Real.dist_eq] at h1 h2 ⊢
  change |max (f₁ (v + g) : ℝ) (f₂ (v + g) : ℝ) - max (f₁ g : ℝ) (f₂ g : ℝ)| < ε
  rw [abs_lt] at h1 h2 ⊢
  have hup : max (f₁ (v + g) : ℝ) (f₂ (v + g) : ℝ) < max (f₁ g : ℝ) (f₂ g : ℝ) + ε :=
    max_lt (by linarith [le_max_left (f₁ g : ℝ) (f₂ g : ℝ)])
      (by linarith [le_max_right (f₁ g : ℝ) (f₂ g : ℝ)])
  have hlo : max (f₁ g : ℝ) (f₂ g : ℝ) < max (f₁ (v + g) : ℝ) (f₂ (v + g) : ℝ) + ε :=
    max_lt (by linarith [le_max_left (f₁ (v + g) : ℝ) (f₂ (v + g) : ℝ)])
      (by linarith [le_max_right (f₁ (v + g) : ℝ) (f₂ (v + g) : ℝ)])
  exact ⟨by linarith, by linarith⟩

private lemma continuous_universalAmbit_val {G : Type u} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] : Continuous (UniversalAmbit.val (G := G)) :=
  continuous_induced_dom

private lemma val_comp_eq {G : Type u} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (x : UniversalAmbit G) {φ : unitInterval → unitInterval} (hφ : Continuous φ)
    (f : RUCFun G) :
    x.val ⟨φ ∘ f.val, rightUniformCont_comp hφ f.property⟩ = φ (x.val f) := by
  let f' : RUCFun G := ⟨φ ∘ f.val, rightUniformCont_comp hφ f.property⟩
  have hcont₁ : Continuous (fun z : UniversalAmbit G ↦ z.val f') :=
    (continuous_apply f').comp (continuous_universalAmbit_val (G := G))
  have hcont₂ : Continuous (fun z : UniversalAmbit G ↦ φ (z.val f)) :=
    hφ.comp ((continuous_apply f).comp (continuous_universalAmbit_val (G := G)))
  refine congr_fun (Continuous.ext_on (denseRange_universalAmbitUnit G) hcont₁ hcont₂ ?_) x
  rintro _ ⟨g, rfl⟩
  rfl

private lemma val_max_eq {G : Type u} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (x : UniversalAmbit G) (f₁ f₂ : RUCFun G) :
    x.val ⟨fun g ↦ max (f₁.val g) (f₂.val g), rightUniformCont_max f₁.property f₂.property⟩ =
      max (x.val f₁) (x.val f₂) := by
  let f' : RUCFun G :=
      ⟨fun g ↦ max (f₁.val g) (f₂.val g), rightUniformCont_max f₁.property f₂.property⟩
  have hcont₁ : Continuous (fun z : UniversalAmbit G ↦ z.val f') :=
    (continuous_apply f').comp (continuous_universalAmbit_val (G := G))
  have hcont₂ : Continuous (fun z : UniversalAmbit G ↦ max (z.val f₁) (z.val f₂)) :=
    ((continuous_apply f₁).comp (continuous_universalAmbit_val (G := G))).max
      ((continuous_apply f₂).comp (continuous_universalAmbit_val (G := G)))
  refine congr_fun (Continuous.ext_on (denseRange_universalAmbitUnit G) hcont₁ hcont₂ ?_) x
  rintro _ ⟨g, rfl⟩
  rfl

/-- The inverse map `UniversalAmbit G → RegularUltrafilter G`, associating to $x \in \mathcal{S}(G)$
the regular ultrafilter of open sets $U$ admitting $f \in \mathrm{RUC}(G, [0, 1])$ with $x(f) < 1$
and $f|_{U^c} = 1$. -/
noncomputable def fromUniversalAmbit (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (x : UniversalAmbit G) : RegularUltrafilter G where
  sets := {U : Set G | IsOpen U ∧ ∃ f : RUCFun G, (x.val f : ℝ) < 1 ∧ ∀ g ∈ Uᶜ, f.val g = 1}
  forall_isOpen U hU := by
    refine ⟨hU.1, ?_⟩
    obtain ⟨f, hfx, hfU⟩ := hU.2
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have h1 : ∀ g : G, f.val g = 1 := fun g ↦ hfU g (by simp [hne])
    let c1 : unitInterval → unitInterval := fun _ ↦ 1
    have hval1 : x.val f = 1 := by
      have heq : f = ⟨c1 ∘ f.val, rightUniformCont_comp continuous_const f.property⟩ := by
        ext g
        exact congr_arg Subtype.val (h1 g)
      rw [heq, val_comp_eq x continuous_const f]
    rw [hval1] at hfx
    exact lt_irrefl (1 : ℝ) hfx
  mem_or_compl_mem {F U} hSI := by
    obtain ⟨f, hf, hf0, hf1⟩ := exists_rightUniformCont_of_strongInclusion hSI
    let rf : RUCFun G := ⟨f, hf⟩
    by_cases hx : (x.val rf : ℝ) < 1
    · exact Or.inl ⟨hSI.isOpen, rf, hx, hf1⟩
    · refine Or.inr ⟨hSI.isClosed.isOpen_compl, ?_⟩
      have hx1 : (x.val rf : ℝ) = 1 := le_antisymm (x.val rf).property.2 (le_of_not_gt hx)
      let φ : unitInterval → unitInterval :=
        fun t ↦ ⟨1 - (t : ℝ), sub_nonneg.mpr t.property.2, sub_le_self _ t.property.1⟩
      have hφ : Continuous φ :=
        Continuous.subtype_mk (continuous_const.sub continuous_subtypeVal) _
      refine ⟨⟨φ ∘ f, rightUniformCont_comp hφ hf⟩, ?_, fun g hg ↦ ?_⟩
      · have heq := val_comp_eq x hφ rf
        change ((x.val ⟨φ ∘ rf.val, rightUniformCont_comp hφ rf.property⟩ : unitInterval) : ℝ) < 1
        rw [heq]
        change 1 - (x.val rf : ℝ) < 1
        rw [hx1]
        norm_num
      · rw [compl_compl] at hg
        ext
        change 1 - (f g : ℝ) = 1
        rw [hf0 g hg]
        norm_num
  exists_closure_strongInclusion {U₁ U₂} h₁ h₂ := by
    obtain ⟨f₁, hx₁, hf₁⟩ := h₁.2
    obtain ⟨f₂, hx₂, hf₂⟩ := h₂.2
    let fmax : RUCFun G :=
        ⟨fun g ↦ max (f₁.val g) (f₂.val g), rightUniformCont_max f₁.property f₂.property⟩
    let c : ℝ := (x.val fmax : ℝ)
    have hc : c < 1 := by
      change (x.val fmax : ℝ) < 1
      rw [val_max_eq x f₁ f₂]
      exact max_lt hx₁ hx₂
    have hc0 : 0 ≤ c := (x.val fmax).property.1
    let r₁ : ℝ := (2 * c + 1) / 3
    let r₂ : ℝ := (c + 2) / 3
    have hr₁_pos : 0 < r₁ := by dsimp only [r₁]; linarith
    have hcr₁ : c < r₁ := by dsimp only [r₁]; linarith
    have hr₁₂ : r₁ < r₂ := by dsimp only [r₁, r₂]; linarith
    have hr₂1 : r₂ < 1 := by dsimp only [r₂]; linarith
    let U : Set G := {g : G | (fmax.val g : ℝ) < r₁}
    have hfmax_cont : Continuous (fun g : G ↦ (fmax.val g : ℝ)) :=
      continuous_subtypeVal.comp fmax.property.continuous
    have hUo : IsOpen U := isOpen_Iio.preimage hfmax_cont
    refine ⟨U, ⟨hUo, ?_⟩, ?_⟩
    · let ψ : unitInterval → unitInterval := fun t ↦
        ⟨min 1 ((t : ℝ) / r₁), le_min zero_le_one
            (div_nonneg t.property.1 hr₁_pos.le), min_le_left _ _⟩
      have hψ : Continuous ψ := Continuous.subtype_mk
        (continuous_const.min (continuous_subtypeVal.div_const r₁)) _
      refine ⟨⟨ψ ∘ fmax.val, rightUniformCont_comp hψ fmax.property⟩, ?_, fun g hg ↦ ?_⟩
      · have heq := val_comp_eq x hψ fmax
        change ((x.val ⟨ψ ∘ fmax.val, rightUniformCont_comp hψ fmax.property⟩ : unitInterval) : ℝ)
            < 1
        rw [heq]
        change min 1 (c / r₁) < 1
        exact min_lt_of_right_lt ((div_lt_one hr₁_pos).mpr hcr₁)
      · ext
        change min 1 ((fmax.val g : ℝ) / r₁) = 1
        have hge : r₁ ≤ (fmax.val g : ℝ) := le_of_not_gt hg
        exact min_eq_left ((one_le_div hr₁_pos).mpr hge)
    · have hSI := strongInclusion_le_lt_of_rightUniformCont fmax.property hr₁₂
      refine hSI.mono isClosed_closure (h₁.1.inter h₂.1) ?_ ?_
      · refine closure_minimal (fun g hg ↦ ?_) (isClosed_Iic.preimage hfmax_cont)
        change (fmax.val g : ℝ) ≤ r₁
        exact le_of_lt hg
      · intro g hg
        by_contra hnot
        rw [Set.mem_inter_iff, not_and_or] at hnot
        have hfmax1 : (fmax.val g : ℝ) = 1 := by
          rcases hnot with hg₁ | hg₂
          · have h1 : (f₁.val g : ℝ) = 1 := congr_arg Subtype.val (hf₁ g hg₁)
            have hle : (f₁.val g : ℝ) ≤ (fmax.val g : ℝ) := le_max_left _ _
            rw [h1] at hle
            exact le_antisymm (fmax.val g).property.2 hle
          · have h2 : (f₂.val g : ℝ) = 1 := congr_arg Subtype.val (hf₂ g hg₂)
            have hle : (f₂.val g : ℝ) ≤ (fmax.val g : ℝ) := le_max_right _ _
            rw [h2] at hle
            exact le_antisymm (fmax.val g).property.2 hle
        have hlt : (fmax.val g : ℝ) < r₂ := hg
        linarith

/-- `toUniversalAmbit G ∘ fromUniversalAmbit G = id`. -/
theorem toUniversalAmbit_fromUniversalAmbit (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (x : UniversalAmbit G) :
    toUniversalAmbit G (fromUniversalAmbit G x) = x := by
  ext f
  change (evalRuc (fromUniversalAmbit G x) f.val : ℝ) = (x.val f : ℝ)
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  let c : ℝ := (x.val f : ℝ)
  let U : Set G := {g : G | |(f.val g : ℝ) - c| < ε / 2}
  have hfcont : Continuous (fun g : G ↦ (f.val g : ℝ)) :=
    continuous_subtypeVal.comp f.property.continuous
  have hUo : IsOpen U := isOpen_Iio.preimage (hfcont.sub continuous_const).abs
  let φ : unitInterval → unitInterval := fun t ↦
    ⟨min 1 (|(t : ℝ) - c| / (ε / 2)),
      le_min zero_le_one (div_nonneg (abs_nonneg _) (half_pos hε).le), min_le_left _ _⟩
  have hφ : Continuous φ := Continuous.subtype_mk
    (continuous_const.min (((continuous_subtypeVal.sub continuous_const).abs).div_const _)) _
  have hU_mem : U ∈ (fromUniversalAmbit G x).sets := by
    refine ⟨hUo, ⟨φ ∘ f.val, rightUniformCont_comp hφ f.property⟩, ?_, fun g hg ↦ ?_⟩
    · have heq := val_comp_eq x hφ f
      change ((x.val ⟨φ ∘ f.val, rightUniformCont_comp hφ f.property⟩ : unitInterval) : ℝ) < 1
      rw [heq]
      change min 1 (|c - c| / (ε / 2)) < 1
      simp
    · ext
      change min 1 (|(f.val g : ℝ) - c| / (ε / 2)) = 1
      have hge : ε / 2 ≤ |(f.val g : ℝ) - c| := le_of_not_gt hg
      exact min_eq_left ((one_le_div (half_pos hε)).mpr hge)
  have hband := band_mem_of_evalRuc (fromUniversalAmbit G x) f.property (half_pos hε)
  obtain ⟨g, hgU, hgB⟩ := (fromUniversalAmbit G x).nonempty_inter hU_mem hband
  have hd1 : dist (evalRuc (fromUniversalAmbit G x) f.val : ℝ) (f.val g : ℝ) < ε / 2 := by
    rw [dist_comm]
    exact Subtype.dist_eq (f.val g) _ ▸ hgB
  have hd2 : dist (f.val g : ℝ) c < ε / 2 := by
    rw [Real.dist_eq]
    exact hgU
  have htri : dist (evalRuc (fromUniversalAmbit G x) f.val : ℝ) c ≤
      dist (evalRuc (fromUniversalAmbit G x) f.val : ℝ) (f.val g : ℝ) + dist (f.val g : ℝ) c :=
    dist_triangle _ _ _
  linarith

/-- `fromUniversalAmbit G ∘ toUniversalAmbit G = id`. -/
theorem fromUniversalAmbit_toUniversalAmbit (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (F : RegularUltrafilter G) :
    fromUniversalAmbit G (toUniversalAmbit G F) = F := by
  ext U
  constructor
  · rintro ⟨hUo, f, hfx, hfU⟩
    let c : ℝ := ((toUniversalAmbit G F).val f : ℝ)
    have hε : 0 < 1 - c := sub_pos.mpr hfx
    have hband := band_mem_of_evalRuc F f.property hε
    refine F.mem_of_subset hband hUo fun g hg ↦ ?_
    by_contra hgU
    have hf1 : (f.val g : ℝ) = 1 := congr_arg Subtype.val (hfU g hgU)
    have hdist : dist (f.val g : ℝ) c < 1 - c := Subtype.dist_eq (f.val g) _ ▸ hg
    rw [hf1, Real.dist_eq, abs_lt] at hdist
    linarith
  · intro hU
    obtain ⟨V, hV, hSI⟩ := F.exists_closure_strongInclusion hU hU
    have hSI' : StrongInclusion (closure V) U :=
      hSI.mono hSI.isClosed (F.forall_isOpen U hU).1 Subset.rfl Set.inter_subset_left
    obtain ⟨f, hf, hf0, hf1⟩ := exists_rightUniformCont_of_strongInclusion hSI'
    refine ⟨(F.forall_isOpen U hU).1, ⟨f, hf⟩, ?_, hf1⟩
    have hband := band_mem_of_evalRuc F hf (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨g, hgV, hgB⟩ := F.nonempty_inter hV hband
    have hfg : (f g : ℝ) = 0 := congr_arg Subtype.val (hf0 g (subset_closure hgV))
    have hdist : dist (f g : ℝ) (evalRuc F f : ℝ) < 1 / 2 := Subtype.dist_eq (f g) _ ▸ hgB
    rw [hfg, Real.dist_eq, abs_lt] at hdist
    change (evalRuc F f : ℝ) < 1
    linarith

/-- `fromUniversalAmbit` is continuous. -/
theorem continuous_fromUniversalAmbit (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] : Continuous (fromUniversalAmbit G) := by
  rw [continuous_generateFrom_iff]
  rintro S ⟨U, hUo, _, rfl⟩
  have heq : fromUniversalAmbit G ⁻¹' basicOpen U =
      ⋃ f ∈ {f : RUCFun G | ∀ g ∈ Uᶜ, f.val g = 1},
        {x : UniversalAmbit G | (x.val f : ℝ) < 1} := by
    ext x
    simp only [Set.mem_preimage, mem_basicOpen_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      exists_prop]
    constructor
    · rintro ⟨_, f, hfx, hfU⟩
      exact ⟨f, hfU, hfx⟩
    · rintro ⟨f, hfU, hfx⟩
      exact ⟨hUo, f, hfx, hfU⟩
  rw [heq]
  refine isOpen_biUnion fun f _ ↦ ?_
  exact isOpen_Iio.preimage
    (continuous_subtypeVal.comp ((continuous_apply f).comp (continuous_universalAmbit_val (G :=
      G))))

/-- Explicit homeomorphism between `RegularUltrafilter G` and `UniversalAmbit G`. -/
@[expose]
noncomputable def homeomorphUniversalAmbit (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] : RegularUltrafilter G ≃ₜ UniversalAmbit G where
  toFun := toUniversalAmbit G
  invFun := fromUniversalAmbit G
  left_inv := fromUniversalAmbit_toUniversalAmbit G
  right_inv := toUniversalAmbit_fromUniversalAmbit G
  continuous_toFun := continuous_toUniversalAmbit G
  continuous_invFun := continuous_fromUniversalAmbit G

/-- Application lemma for `homeomorphUniversalAmbit`. -/
@[simp]
theorem homeomorphUniversalAmbit_apply (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (F : RegularUltrafilter G) :
    homeomorphUniversalAmbit G F = toUniversalAmbit G F := rfl

/-- `RegularUltrafilter G` is compact. -/
instance instCompactSpace (G : Type u) [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] :
    CompactSpace (RegularUltrafilter G) :=
  (homeomorphUniversalAmbit G).symm.compactSpace

/-- The left $G$-action on `RegularUltrafilter G` is jointly continuous. -/
instance instContinuousVAdd (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] : ContinuousVAdd G (RegularUltrafilter G) where
  continuous_vadd := by
    have heq : (fun p : G × RegularUltrafilter G ↦ p.1 +ᵥ p.2) =
        (homeomorphUniversalAmbit G).symm ∘
          (fun p : G × RegularUltrafilter G ↦ p.1 +ᵥ homeomorphUniversalAmbit G p.2) := by
      funext ⟨g, F⟩
      change leftTranslate g F = (homeomorphUniversalAmbit G).symm (g +ᵥ toUniversalAmbit G F)
      rw [← toUniversalAmbit_leftTranslate]
      exact ((homeomorphUniversalAmbit G).left_inv (leftTranslate g F)).symm
    rw [heq]
    exact (homeomorphUniversalAmbit G).continuous_symm.comp
      ((continuous_fst.vadd ((homeomorphUniversalAmbit G).continuous.comp continuous_snd)))

/-- The principal embedding $g \mapsto \mathrm{principal}(g)$ has dense range in
`RegularUltrafilter G`. -/
theorem denseRange_principal (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] : DenseRange (principal (G := G)) := by
  intro F
  rw [mem_closure_iff]
  intro O hOo hFO
  obtain ⟨_, hmem, ⟨g, rfl⟩⟩ :=
    mem_closure_iff.mp (denseRange_universalAmbitUnit G (homeomorphUniversalAmbit G F))
      ((homeomorphUniversalAmbit G).symm ⁻¹' O)
      (hOo.preimage (homeomorphUniversalAmbit G).continuous_symm)
      (by
        change (homeomorphUniversalAmbit G).symm (homeomorphUniversalAmbit G F) ∈ O
        rwa [Homeomorph.symm_apply_apply])
  refine ⟨principal g, ?_, ⟨g, rfl⟩⟩
  change (homeomorphUniversalAmbit G).symm (universalAmbitUnit G g) ∈ O at hmem
  rwa [← toUniversalAmbit_principal G g, ← homeomorphUniversalAmbit_apply,
    Homeomorph.symm_apply_apply] at hmem

/-- `(RegularUltrafilter G, principal 0)` is a $G$-ambit. -/
theorem isAmbit_principal_zero (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] : IsAmbit G (principal (0 : G)) := by
  rw [isAmbit_iff]
  have horb : AddAction.orbit G (principal (0 : G)) = Set.range (principal (G := G)) := by
    ext F
    simp only [AddAction.mem_orbit_iff, Set.mem_range]
    have hstep : ∀ g : G, g +ᵥ principal (0 : G) = principal g := fun g ↦ by
      change leftTranslate g (principal 0) = principal g
      simp
    simp only [hstep]
  rw [horb]
  exact denseRange_principal G

/-- Pointed equivariant homeomorphism between `(RegularUltrafilter G, principal 0)` and the
canonical universal ambit `(UniversalAmbit G, universalAmbitBase G)`. -/
noncomputable def ambitEquivUniversalAmbit (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] :
    AmbitEquiv G (principal (0 : G)) (universalAmbitBase G) where
  toHomeomorph := homeomorphUniversalAmbit G
  map_vadd' g F := toUniversalAmbit_leftTranslate G g F
  map_base' := toUniversalAmbit_principal G 0

end TopologyAndUniversalAmbit

end RegularUltrafilter

end RegularUltrafilterDef

/-- **Universality of the regular ultrafilter ambit**: for every topological additive group $G$ in
universe $u$, `(RegularUltrafilter G, RegularUltrafilter.principal 0)` is a universal $G$-ambit
in universe $u$. -/
theorem isUniversalAmbit_regularUltrafilter (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] :
    IsUniversalAmbit G (RegularUltrafilter.principal (0 : G)) :=
  (isUniversalAmbit_universalAmbit G).of_ambitEquiv
    (RegularUltrafilter.ambitEquivUniversalAmbit G).symm

end AddAction
