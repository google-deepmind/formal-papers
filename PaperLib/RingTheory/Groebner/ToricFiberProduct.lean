module

public import PaperLib.RingTheory.MvPolynomial.ToricFiberProduct
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Groebner.Buchberger
public import TauCeti.RingTheory.MvPolynomial.MonomialOrder
public import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Basic

import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm

/-!
# Degree-Bounded Gröbner Bases and Toric Fiber Products

This module introduces degree bounds and quadratic homogeneity on Gröbner bases of polynomial
ideals over a field and establishes Sullivant's codimension-zero toric fiber product theorem for
Gröbner bases:

1. **Degree-bounded and quadratic Gröbner bases**:
   For a field `K`, a variable type `σ`, an ideal `I : Ideal (MvPolynomial σ K)`, and `d : ℕ`,
   `MonomialOrder.HasBoundedDegreeGroebnerBasis K I d` states that `I` admits a finite Gröbner
   basis `G` with respect to some monomial order `m : MonomialOrder σ` whose nonzero members have
   total degree at most `d`. Furthermore, `MonomialOrder.HasQuadraticGroebnerBasis K I` states
   that `I` admits a finite Gröbner basis whose nonzero members are homogeneous of total degree
   `2`, implying `MonomialOrder.HasBoundedDegreeGroebnerBasis K I 2` via
   `MonomialOrder.HasQuadraticGroebnerBasis.hasBoundedDegreeGroebnerBasis`.
2. **Sullivant's codimension-zero toric fiber product Gröbner basis theorem**:
   Let `a₁ : ι₁ → M₁` and `a₂ : ι₂ → M₂` be finite height-1 configurations equipped with fiber
   label maps `c₁ : ι₁ → C`, `c₂ : ι₂ → C` factored through additive monoid homomorphisms
   `π₁ : M₁ →+ (C →₀ ℕ)`, `π₂ : M₂ →+ (C →₀ ℕ)` (`π₁ (a₁ i) = single (c₁ i) 1`,
   `π₂ (a₂ j) = single (c₂ j) 1`). For every `d ≥ 2`, if the toric ideals of `a₁` and `a₂` admit
   Gröbner bases in degree at most `d`, then so does the toric ideal of their codimension-zero
   fiber product `TauCeti.fiberProdConfig a₁ a₂ c₁ c₂` on `TauCeti.FiberProdIdx c₁ c₂`.
3. **Quadratic specialization and Segre witness**:
   When both factor toric ideals admit homogeneous quadratic Gröbner bases, the fiber product
   toric ideal also admits a homogeneous quadratic Gröbner basis
   (`MonomialOrder.hasQuadraticGroebnerBasis_toricIdeal_fiberProdConfig`), instantiated on the
   `2 × 2` Segre configuration on `Fin 2 × Fin 2` over `ℚ`.

## Main declarations

* `MonomialOrder.HasBoundedDegreeGroebnerBasis`,
  `MonomialOrder.hasBoundedDegreeGroebnerBasis_iff`,
  `MonomialOrder.HasBoundedDegreeGroebnerBasis.mono`.
* `MonomialOrder.HasQuadraticGroebnerBasis`,
  `MonomialOrder.hasQuadraticGroebnerBasis_iff`,
  `MonomialOrder.HasQuadraticGroebnerBasis.hasBoundedDegreeGroebnerBasis`.
* `MonomialOrder.hasBoundedDegreeGroebnerBasis_toricIdeal_fiberProdConfig`,
  `MonomialOrder.hasQuadraticGroebnerBasis_toricIdeal_fiberProdConfig`.
* `MonomialOrder.hasQuadraticGroebnerBasis_toricIdeal_segreTwoByTwo`.

## References

* S. Sullivant, *Toric fiber products*, J. Algebra 316 (2007), no. 2, 560–577, Theorem 3.10.
* B. Sturmfels and S. Sullivant, *Toric geometry of cuts and splits*, Michigan Math. J. 57
  (2008), 689–709, Theorem 2.1.
* Hidefumi Ohsugi, *Quadratic Gröbner bases for cut ideals of cycles and ring graphs*,
  arXiv:2609.11512 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MvPolynomial TauCeti
open scoped MonomialOrder

namespace MonomialOrder

universe u

/-! ### 1. Degree-bounded and quadratic Gröbner bases -/

section BoundedDegree

variable (K : Type*) [Field K] {σ : Type u}

/-- An ideal `I` of `MvPolynomial σ K` has a Gröbner basis in degree at most `d` if there exist a
monomial order `m` on `σ` and a finite Gröbner basis `G` of `I` for `m` whose nonzero members have
total degree at most `d`. -/
def HasBoundedDegreeGroebnerBasis (I : Ideal (MvPolynomial σ K)) (d : ℕ) : Prop :=
  ∃ (m : MonomialOrder.{u, u} σ) (G : Finset (MvPolynomial σ K)),
    m.IsGroebnerBasis (G : Set (MvPolynomial σ K)) I ∧ ∀ g ∈ G, g ≠ 0 → g.totalDegree ≤ d

/-- Unfolding lemma for `MonomialOrder.HasBoundedDegreeGroebnerBasis`. -/
@[simp]
theorem hasBoundedDegreeGroebnerBasis_iff (I : Ideal (MvPolynomial σ K)) (d : ℕ) :
    HasBoundedDegreeGroebnerBasis K I d ↔
      ∃ (m : MonomialOrder.{u, u} σ) (G : Finset (MvPolynomial σ K)),
        m.IsGroebnerBasis (G : Set (MvPolynomial σ K)) I ∧ ∀ g ∈ G, g ≠ 0 → g.totalDegree ≤ d :=
  Iff.rfl

/-- Having a Gröbner basis in degree at most `d₁` implies having one in degree at most `d₂`
whenever `d₁ ≤ d₂`. -/
theorem HasBoundedDegreeGroebnerBasis.mono {I : Ideal (MvPolynomial σ K)} {d₁ d₂ : ℕ}
    (h : HasBoundedDegreeGroebnerBasis K I d₁) (hd : d₁ ≤ d₂) :
    HasBoundedDegreeGroebnerBasis K I d₂ := by
  obtain ⟨m, G, hG, hdeg⟩ := h
  exact ⟨m, G, hG, fun g hg hg0 ↦ (hdeg g hg hg0).trans hd⟩

/-- An ideal `I` of `MvPolynomial σ K` has a quadratic Gröbner basis if there exist a monomial
order `m` on `σ` and a finite Gröbner basis `G` of `I` for `m` whose nonzero members are
homogeneous of total degree `2`. -/
def HasQuadraticGroebnerBasis (I : Ideal (MvPolynomial σ K)) : Prop :=
  ∃ (m : MonomialOrder.{u, u} σ) (G : Finset (MvPolynomial σ K)),
    m.IsGroebnerBasis (G : Set (MvPolynomial σ K)) I ∧ ∀ g ∈ G, g ≠ 0 → g.IsHomogeneous 2

/-- Unfolding lemma for `MonomialOrder.HasQuadraticGroebnerBasis`. -/
@[simp]
theorem hasQuadraticGroebnerBasis_iff (I : Ideal (MvPolynomial σ K)) :
    HasQuadraticGroebnerBasis K I ↔
      ∃ (m : MonomialOrder.{u, u} σ) (G : Finset (MvPolynomial σ K)),
        m.IsGroebnerBasis (G : Set (MvPolynomial σ K)) I ∧
          ∀ g ∈ G, g ≠ 0 → g.IsHomogeneous 2 :=
  Iff.rfl

end BoundedDegree

/-- Every ideal admitting a quadratic Gröbner basis admits a Gröbner basis in total degree at most
`2`. -/
theorem HasQuadraticGroebnerBasis.hasBoundedDegreeGroebnerBasis
    {K : Type*} [Field K] {σ : Type u} {I : Ideal (MvPolynomial σ K)}
    (h : HasQuadraticGroebnerBasis K I) :
    HasBoundedDegreeGroebnerBasis K I 2 := by
  obtain ⟨m, G, hG, hhom⟩ := h
  exact ⟨m, G, hG, fun g hg hg0 ↦ ((hhom g hg hg0).totalDegree hg0).le⟩

/-! ### 2. Sullivant's codimension-zero toric fiber product Gröbner basis theorem -/

section FiberProductGroebner

private noncomputable def orderOfEquiv {σ τ : Type*} (e : σ ≃ τ) (m₀ : MonomialOrder τ) :
    MonomialOrder σ where
  syn := m₀.syn
  isOrderedAddMonoid_syn := m₀.isOrderedAddMonoid_syn
  toSyn := (Finsupp.domCongr e).trans m₀.toSyn
  toSyn_monotone _ _ h := m₀.toSyn_monotone (fun y ↦ h (e.symm y))

private noncomputable def projFst {ι₁ ι₂ C : Type*} {c₁ : ι₁ → C} {c₂ : ι₂ → C}
    (u : FiberProdIdx c₁ c₂ →₀ ℕ) : ι₁ →₀ ℕ :=
  u.mapDomain (fun p ↦ p.val.1)

private noncomputable def projSnd {ι₁ ι₂ C : Type*} {c₁ : ι₁ → C} {c₂ : ι₂ → C}
    (u : FiberProdIdx c₁ c₂ →₀ ℕ) : ι₂ →₀ ℕ :=
  u.mapDomain (fun p ↦ p.val.2)

private lemma projFst_add {ι₁ ι₂ C : Type*} {c₁ : ι₁ → C} {c₂ : ι₂ → C}
    (u v : FiberProdIdx c₁ c₂ →₀ ℕ) : projFst (u + v) = projFst u + projFst v :=
  Finsupp.mapDomain_add

private lemma projSnd_add {ι₁ ι₂ C : Type*} {c₁ : ι₁ → C} {c₂ : ι₂ → C}
    (u v : FiberProdIdx c₁ c₂ →₀ ℕ) : projSnd (u + v) = projSnd u + projSnd v :=
  Finsupp.mapDomain_add

private lemma sum_projFst {ι₁ ι₂ C : Type*} {c₁ : ι₁ → C} {c₂ : ι₂ → C}
    (u : FiberProdIdx c₁ c₂ →₀ ℕ) :
    (projFst u).sum (fun _ k ↦ k) = u.sum (fun _ k ↦ k) :=
  Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma sum_projSnd {ι₁ ι₂ C : Type*} {c₁ : ι₁ → C} {c₂ : ι₂ → C}
    (u : FiberProdIdx c₁ c₂ →₀ ℕ) :
    (projSnd u).sum (fun _ k ↦ k) = u.sum (fun _ k ↦ k) :=
  Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma linearCombination_fiberProdConfig_fst {ι₁ ι₂ M₁ M₂ C : Type*}
    [AddCommMonoid M₁] [AddCommMonoid M₂] {a₁ : ι₁ → M₁} {a₂ : ι₂ → M₂}
    {c₁ : ι₁ → C} {c₂ : ι₂ → C} (u : FiberProdIdx c₁ c₂ →₀ ℕ) :
    (Finsupp.linearCombination ℕ (fiberProdConfig a₁ a₂ c₁ c₂) u).1 =
      Finsupp.linearCombination ℕ a₁ (projFst u) := by
  change (AddMonoidHom.fst M₁ M₂)
    (Finsupp.linearCombination ℕ (fiberProdConfig a₁ a₂ c₁ c₂) u) = _
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum, projFst]
  symm
  exact Finsupp.sum_mapDomain_index (f := fun p : FiberProdIdx c₁ c₂ ↦ p.val.1)
    (h := fun i k ↦ k • a₁ i) (fun _ ↦ zero_smul ℕ _) (fun _ _ _ ↦ add_smul _ _ _)

private lemma linearCombination_fiberProdConfig_snd {ι₁ ι₂ M₁ M₂ C : Type*}
    [AddCommMonoid M₁] [AddCommMonoid M₂] {a₁ : ι₁ → M₁} {a₂ : ι₂ → M₂}
    {c₁ : ι₁ → C} {c₂ : ι₂ → C} (u : FiberProdIdx c₁ c₂ →₀ ℕ) :
    (Finsupp.linearCombination ℕ (fiberProdConfig a₁ a₂ c₁ c₂) u).2 =
      Finsupp.linearCombination ℕ a₂ (projSnd u) := by
  change (AddMonoidHom.snd M₁ M₂)
    (Finsupp.linearCombination ℕ (fiberProdConfig a₁ a₂ c₁ c₂) u) = _
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum, projSnd]
  symm
  exact Finsupp.sum_mapDomain_index (f := fun p : FiberProdIdx c₁ c₂ ↦ p.val.2)
    (h := fun j k ↦ k • a₂ j) (fun _ ↦ zero_smul ℕ _) (fun _ _ _ ↦ add_smul _ _ _)

private lemma mapDomain_color_eq {ι M C : Type*} [AddCommMonoid M] {a : ι → M} {c : ι → C}
    {π : M →+ (C →₀ ℕ)} (hπ : ∀ i, π (a i) = Finsupp.single (c i) 1) (u : ι →₀ ℕ) :
    u.mapDomain c = π (Finsupp.linearCombination ℕ a u) := by
  classical
  rw [Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.mapDomain]
  refine Finsupp.sum_congr fun i _ ↦ ?_
  rw [map_nsmul, hπ i, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma sum_eq_of_linearCombination_eq {ι M C : Type*} [AddCommMonoid M] {a : ι → M}
    {c : ι → C} {π : M →+ (C →₀ ℕ)} (hπ : ∀ i, π (a i) = Finsupp.single (c i) 1)
    {u v : ι →₀ ℕ} (hlin : Finsupp.linearCombination ℕ a u = Finsupp.linearCombination ℕ a v) :
    u.sum (fun _ k ↦ k) = v.sum (fun _ k ↦ k) := by
  have hmap : u.mapDomain c = v.mapDomain c := by
    rw [mapDomain_color_eq hπ u, mapDomain_color_eq hπ v, hlin]
  have hsum := congrArg (fun f : C →₀ ℕ ↦ f.sum (fun _ k ↦ k)) hmap
  rwa [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at hsum

private lemma mapDomain_proj_color_eq {ι₁ ι₂ C : Type*} {c₁ : ι₁ → C} {c₂ : ι₂ → C}
    (u : FiberProdIdx c₁ c₂ →₀ ℕ) :
    (projFst u).mapDomain c₁ = (projSnd u).mapDomain c₂ := by
  rw [projFst, projSnd, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1; funext p; exact p.property

private lemma exists_mem_support_of_mapDomain_pos {α β : Type*} (f : α → β) (u : α →₀ ℕ) (b : β)
    (hb : 0 < (u.mapDomain f) b) : ∃ a ∈ u.support, f a = b := by
  classical
  exact Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hb.ne'))

private lemma mapDomain_pos_of_mem_support {α β : Type*} (f : α → β) (u : α →₀ ℕ) {a : α}
    (ha : a ∈ u.support) : 0 < (u.mapDomain f) (f a) := by
  classical
  have heq : (u.mapDomain f) (f a) = ∑ x ∈ u.support with f a = f x, u x := by
    simp [Finsupp.mapDomain, Finsupp.sum, Finsupp.single_apply, Finset.sum_ite]
  rw [heq]
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha))
    (Finset.single_le_sum (f := fun x ↦ u x) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨ha, rfl⟩))

private lemma finsupp_sub_single_add {α : Type*} (u : α →₀ ℕ) {a : α}
    (ha : 0 < u a) : u - Finsupp.single a 1 + Finsupp.single a 1 = u := by
  classical
  ext x
  by_cases hxa : x = a
  · subst hxa; simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
  · simp [hxa]

private lemma sum_eq_zero_iff {α : Type*} (u : α →₀ ℕ) :
    u.sum (fun _ k ↦ k) = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ Finsupp.ext fun a ↦ ?_, fun h ↦ by simp [h]⟩
  rw [zero_apply]; by_contra ha
  have hle : u a ≤ u.sum (fun _ k ↦ k) :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr ha)
  omega

private lemma exists_pairing_of_mapDomain_eq {ι₁ ι₂ C : Type*} {c₁ : ι₁ → C} {c₂ : ι₂ → C} :
    ∀ n : ℕ, ∀ (u₁ : ι₁ →₀ ℕ) (u₂ : ι₂ →₀ ℕ),
      u₁.sum (fun _ k ↦ k) = n → u₁.mapDomain c₁ = u₂.mapDomain c₂ →
        ∃ z : FiberProdIdx c₁ c₂ →₀ ℕ, projFst z = u₁ ∧ projSnd z = u₂ := by
  classical
  intro n
  induction n with
  | zero =>
    intro u₁ u₂ hu₁ hmap
    have h2sum : u₂.sum (fun _ k ↦ k) = 0 := by
      have := congrArg (fun f : C →₀ ℕ ↦ f.sum (fun _ k ↦ k)) hmap
      rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at this
      omega
    exact ⟨0, by simp [projFst, (sum_eq_zero_iff u₁).mp hu₁],
      by simp [projSnd, (sum_eq_zero_iff u₂).mp h2sum]⟩
  | succ n ih =>
    intro u₁ u₂ hu₁ hmap
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr
      (show u₁ ≠ 0 by intro h0; subst h0; simp at hu₁)
    have hi_pos : 0 < u₁ i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hc_pos : 0 < (u₂.mapDomain c₂) (c₁ i) := hmap ▸ mapDomain_pos_of_mem_support c₁ u₁ hi
    obtain ⟨j, hj, hcj⟩ := exists_mem_support_of_mapDomain_pos c₂ u₂ (c₁ i) hc_pos
    have hj_pos : 0 < u₂ j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    have hu₁_eq : u₁ = (u₁ - Finsupp.single i 1) + Finsupp.single i 1 :=
      (finsupp_sub_single_add u₁ hi_pos).symm
    have hu₂_eq : u₂ = (u₂ - Finsupp.single j 1) + Finsupp.single j 1 :=
      (finsupp_sub_single_add u₂ hj_pos).symm
    have hu₁'_sum : (u₁ - Finsupp.single i 1).sum (fun _ k ↦ k) = n := by
      have := congrArg (fun f : ι₁ →₀ ℕ ↦ f.sum (fun _ k ↦ k)) hu₁_eq
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl] at this; omega
    have hmap' : (u₁ - Finsupp.single i 1).mapDomain c₁ =
        (u₂ - Finsupp.single j 1).mapDomain c₂ := by
      rw [hu₁_eq, hu₂_eq, Finsupp.mapDomain_add, Finsupp.mapDomain_add,
        Finsupp.mapDomain_single, Finsupp.mapDomain_single, hcj] at hmap
      exact add_right_cancel hmap
    obtain ⟨z', hz'1, hz'2⟩ := ih _ _ hu₁'_sum hmap'
    refine ⟨z' + Finsupp.single ⟨(i, j), hcj.symm⟩ 1, ?_, ?_⟩
    · rw [projFst_add]
      dsimp only [projFst]
      rw [Finsupp.mapDomain_single]
      exact (congrArg (· + Finsupp.single i 1) hz'1).trans hu₁_eq.symm
    · rw [projSnd_add]
      dsimp only [projSnd]
      rw [Finsupp.mapDomain_single]
      exact (congrArg (· + Finsupp.single j 1) hz'2).trans hu₂_eq.symm

private lemma exists_le_projFst_eq {ι₁ ι₂ C : Type*} {c₁ : ι₁ → C} {c₂ : ι₂ → C} :
    ∀ n : ℕ, ∀ (d₁ : ι₁ →₀ ℕ) (u : FiberProdIdx c₁ c₂ →₀ ℕ),
      d₁.sum (fun _ k ↦ k) = n → d₁ ≤ projFst u →
        ∃ z₁ : FiberProdIdx c₁ c₂ →₀ ℕ, z₁ ≤ u ∧ projFst z₁ = d₁ := by
  classical
  intro n
  induction n with
  | zero =>
    intro d₁ u hd₁ _
    exact ⟨0, bot_le, by simp [projFst, (sum_eq_zero_iff d₁).mp hd₁]⟩
  | succ n ih =>
    intro d₁ u hd₁ hle
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr
      (show d₁ ≠ 0 by intro h0; subst h0; simp at hd₁)
    have hi_pos : 0 < d₁ i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    obtain ⟨p, hp, hpi⟩ :=
      exists_mem_support_of_mapDomain_pos (fun q : FiberProdIdx c₁ c₂ ↦ q.val.1) u i
        (lt_of_lt_of_le hi_pos (hle i))
    have hp_pos : 0 < u p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hd₁_eq : d₁ = (d₁ - Finsupp.single i 1) + Finsupp.single i 1 :=
      (finsupp_sub_single_add d₁ hi_pos).symm
    have hu_eq : u = (u - Finsupp.single p 1) + Finsupp.single p 1 :=
      (finsupp_sub_single_add u hp_pos).symm
    have hd₁'_sum : (d₁ - Finsupp.single i 1).sum (fun _ k ↦ k) = n := by
      have := congrArg (fun f : ι₁ →₀ ℕ ↦ f.sum (fun _ k ↦ k)) hd₁_eq
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl] at this; omega
    have hle' : d₁ - Finsupp.single i 1 ≤ projFst (u - Finsupp.single p 1) := by
      intro x
      have hx := hle x
      rw [hd₁_eq, hu_eq, projFst_add] at hx
      have hps : projFst (Finsupp.single p 1) = Finsupp.single i 1 := by
        rw [projFst, Finsupp.mapDomain_single, hpi]
      rw [hps] at hx
      exact Nat.le_of_add_le_add_right hx
    obtain ⟨z', hz'le, hz'proj⟩ := ih _ _ hd₁'_sum hle'
    refine ⟨z' + Finsupp.single p 1, ?_, ?_⟩
    · rw [hu_eq]; intro q; exact Nat.add_le_add_right (hz'le q) _
    · have hps : projFst (Finsupp.single p 1) = Finsupp.single i 1 := by
        rw [projFst, Finsupp.mapDomain_single, hpi]
      rw [projFst_add, hps, hz'proj, ← hd₁_eq]

private noncomputable def fiberProdInvWeight {ι₁ ι₂ C : Type*} [Fintype ι₁] [Fintype ι₂]
    {c₁ : ι₁ → C} {c₂ : ι₂ → C} (p : FiberProdIdx c₁ c₂) : ℕ :=
  (Fintype.card ι₁ + 1) * (Fintype.card ι₂ + 1) -
    (Fintype.equivFin ι₁ p.val.1).val * (Fintype.equivFin ι₂ p.val.2).val

private noncomputable def fiberProdPhi {ι₁ ι₂ C : Type*} [Fintype ι₁] [Fintype ι₂]
    {c₁ : ι₁ → C} {c₂ : ι₂ → C} [Fintype (FiberProdIdx c₁ c₂)]
    (m₁ : MonomialOrder ι₁) (m₂ : MonomialOrder ι₂) :
    (FiberProdIdx c₁ c₂ →₀ ℕ) →+
      (m₁.syn ×ₗ (m₂.syn ×ₗ (ℕ ×ₗ
        (orderOfEquiv (Fintype.equivFin (FiberProdIdx c₁ c₂))
          (MonomialOrder.lex (σ := Fin (Fintype.card (FiberProdIdx c₁ c₂))))).syn))) :=
  let σ := FiberProdIdx c₁ c₂
  let m_tie : MonomialOrder σ :=
    orderOfEquiv (Fintype.equivFin σ) (MonomialOrder.lex (σ := Fin (Fintype.card σ)))
  let p₁Hom : (σ →₀ ℕ) →+ (ι₁ →₀ ℕ) := Finsupp.mapDomain.addMonoidHom (fun p : σ ↦ p.val.1)
  let p₂Hom : (σ →₀ ℕ) →+ (ι₂ →₀ ℕ) := Finsupp.mapDomain.addMonoidHom (fun p : σ ↦ p.val.2)
  (toLexAddEquiv _).toAddMonoidHom.comp
    ((m₁.toSyn.toAddMonoidHom.comp p₁Hom).prod
      ((toLexAddEquiv _).toAddMonoidHom.comp
        ((m₂.toSyn.toAddMonoidHom.comp p₂Hom).prod
          ((toLexAddEquiv _).toAddMonoidHom.comp
            ((Finsupp.weight (fiberProdInvWeight (c₁ := c₁) (c₂ := c₂))).prod
              m_tie.toSyn.toAddMonoidHom)))))

private lemma fiberProdPhi_injective {ι₁ ι₂ C : Type*} [Fintype ι₁] [Fintype ι₂]
    {c₁ : ι₁ → C} {c₂ : ι₂ → C} [Fintype (FiberProdIdx c₁ c₂)]
    (m₁ : MonomialOrder ι₁) (m₂ : MonomialOrder ι₂) :
    Function.Injective (fiberProdPhi (c₁ := c₁) (c₂ := c₂) m₁ m₂) := by
  intro a b h
  let m_tie := orderOfEquiv (Fintype.equivFin (FiberProdIdx c₁ c₂))
    (MonomialOrder.lex (σ := Fin (Fintype.card (FiberProdIdx c₁ c₂))))
  have h4 : m_tie.toSyn a = m_tie.toSyn b :=
    congrArg (fun x ↦ (ofLex (ofLex (ofLex x).2).2).2) h
  exact m_tie.toSyn.injective h4

private noncomputable def fiberProdOrder {ι₁ ι₂ C : Type*} [Fintype ι₁] [Fintype ι₂]
    {c₁ : ι₁ → C} {c₂ : ι₂ → C} [Fintype (FiberProdIdx c₁ c₂)]
    (m₁ : MonomialOrder ι₁) (m₂ : MonomialOrder ι₂) :
    MonomialOrder (FiberProdIdx c₁ c₂) :=
  let σ := FiberProdIdx c₁ c₂
  let m_tie : MonomialOrder σ :=
    orderOfEquiv (Fintype.equivFin σ) (MonomialOrder.lex (σ := Fin (Fintype.card σ)))
  let Φ := fiberProdPhi (c₁ := c₁) (c₂ := c₂) m₁ m₂
  { syn := AddMonoidHom.mrange Φ
    isOrderedAddMonoid_syn :=
      { add_le_add_left := fun a b h c ↦
          add_le_add_left (α := m₁.syn ×ₗ (m₂.syn ×ₗ (ℕ ×ₗ m_tie.syn))) h c.val }
    toSyn :=
      { toFun := fun a ↦ ⟨Φ a, ⟨a, rfl⟩⟩
        invFun := fun y ↦ Classical.choose y.property
        left_inv := fun a ↦
          fiberProdPhi_injective m₁ m₂ (Classical.choose_spec (⟨a, rfl⟩ : ∃ x, Φ x = Φ a))
        right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.property)
        map_add' := fun a b ↦ Subtype.ext (map_add Φ a b) }
    toSyn_monotone := by
      intro a b hab
      obtain ⟨w, rfl⟩ := exists_add_of_le hab
      have h1 : m₁.toSyn (projFst a) ≤ m₁.toSyn (projFst (a + w)) :=
        m₁.toSyn_monotone (by rw [projFst_add]; exact le_self_add)
      have h2 : m₂.toSyn (projSnd a) ≤ m₂.toSyn (projSnd (a + w)) :=
        m₂.toSyn_monotone (by rw [projSnd_add]; exact le_self_add)
      have h3 : Finsupp.weight (fiberProdInvWeight (c₁ := c₁) (c₂ := c₂)) a ≤
          Finsupp.weight (fiberProdInvWeight (c₁ := c₁) (c₂ := c₂)) (a + w) := by
        rw [map_add]; exact le_self_add
      have h4 : m_tie.toSyn a ≤ m_tie.toSyn (a + w) := m_tie.toSyn_monotone le_self_add
      apply Subtype.coe_le_coe.1
      change Φ a ≤ Φ (a + w)
      apply Prod.Lex.le_iff.2
      rcases lt_or_eq_of_le h1 with h1' | h1'
      · exact Or.inl h1'
      · refine Or.inr ⟨h1', Prod.Lex.le_iff.2 ?_⟩
        rcases lt_or_eq_of_le h2 with h2' | h2'
        · exact Or.inl h2'
        · refine Or.inr ⟨h2', Prod.Lex.le_iff.2 ?_⟩
          rcases lt_or_eq_of_le h3 with h3' | h3'
          · exact Or.inl h3'
          · exact Or.inr ⟨h3', h4⟩ }

private lemma fiberProdOrder_lt_of_projFst_lt {ι₁ ι₂ C : Type*} [Fintype ι₁] [Fintype ι₂]
    {c₁ : ι₁ → C} {c₂ : ι₂ → C} [Fintype (FiberProdIdx c₁ c₂)]
    {m₁ : MonomialOrder ι₁} {m₂ : MonomialOrder ι₂}
    {a b : FiberProdIdx c₁ c₂ →₀ ℕ} (h : projFst a ≺[m₁] projFst b) :
    a ≺[fiberProdOrder m₁ m₂] b :=
  Subtype.coe_lt_coe.1 (Prod.Lex.lt_iff.2 (Or.inl h))

private lemma fiberProdOrder_lt_of_projSnd_lt {ι₁ ι₂ C : Type*} [Fintype ι₁] [Fintype ι₂]
    {c₁ : ι₁ → C} {c₂ : ι₂ → C} [Fintype (FiberProdIdx c₁ c₂)]
    {m₁ : MonomialOrder ι₁} {m₂ : MonomialOrder ι₂}
    {a b : FiberProdIdx c₁ c₂ →₀ ℕ} (h1 : projFst a = projFst b) (h2 : projSnd a ≺[m₂] projSnd b) :
    a ≺[fiberProdOrder m₁ m₂] b :=
  Subtype.coe_lt_coe.1 (Prod.Lex.lt_iff.2
    (Or.inr ⟨congrArg m₁.toSyn h1, Prod.Lex.lt_iff.2 (Or.inl h2)⟩))

private lemma fiberProdOrder_lt_of_weight_lt {ι₁ ι₂ C : Type*} [Fintype ι₁] [Fintype ι₂]
    {c₁ : ι₁ → C} {c₂ : ι₂ → C} [Fintype (FiberProdIdx c₁ c₂)]
    {m₁ : MonomialOrder ι₁} {m₂ : MonomialOrder ι₂}
    {a b : FiberProdIdx c₁ c₂ →₀ ℕ} (h1 : projFst a = projFst b) (h2 : projSnd a = projSnd b)
    (hw : Finsupp.weight (fiberProdInvWeight (c₁ := c₁) (c₂ := c₂)) a <
      Finsupp.weight (fiberProdInvWeight (c₁ := c₁) (c₂ := c₂)) b) :
    a ≺[fiberProdOrder m₁ m₂] b :=
  Subtype.coe_lt_coe.1 (Prod.Lex.lt_iff.2 (Or.inr ⟨congrArg m₁.toSyn h1,
    Prod.Lex.lt_iff.2 (Or.inr ⟨congrArg m₂.toSyn h2, Prod.Lex.lt_iff.2 (Or.inl hw)⟩)⟩))

private lemma projFst_le_of_fiberProdOrder_le {ι₁ ι₂ C : Type*} [Fintype ι₁] [Fintype ι₂]
    {c₁ : ι₁ → C} {c₂ : ι₂ → C} [Fintype (FiberProdIdx c₁ c₂)]
    {m₁ : MonomialOrder ι₁} {m₂ : MonomialOrder ι₂}
    {a b : FiberProdIdx c₁ c₂ →₀ ℕ} (h : a ≼[fiberProdOrder m₁ m₂] b) :
    projFst a ≼[m₁] projFst b := by
  have h' : fiberProdPhi (c₁ := c₁) (c₂ := c₂) m₁ m₂ a ≤
      fiberProdPhi (c₁ := c₁) (c₂ := c₂) m₁ m₂ b := Subtype.coe_le_coe.2 h
  rcases Prod.Lex.le_iff.1 h' with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact le_of_eq h1

private lemma projSnd_le_of_fiberProdOrder_le {ι₁ ι₂ C : Type*} [Fintype ι₁] [Fintype ι₂]
    {c₁ : ι₁ → C} {c₂ : ι₂ → C} [Fintype (FiberProdIdx c₁ c₂)]
    {m₁ : MonomialOrder ι₁} {m₂ : MonomialOrder ι₂}
    {a b : FiberProdIdx c₁ c₂ →₀ ℕ} (h : a ≼[fiberProdOrder m₁ m₂] b)
    (h1 : projFst a = projFst b) : projSnd a ≼[m₂] projSnd b := by
  have h' : fiberProdPhi (c₁ := c₁) (c₂ := c₂) m₁ m₂ a ≤
      fiberProdPhi (c₁ := c₁) (c₂ := c₂) m₁ m₂ b := Subtype.coe_le_coe.2 h
  rcases Prod.Lex.le_iff.1 h' with hlt | ⟨_, h2⟩
  · exact absurd (congrArg m₁.toSyn h1) hlt.ne
  · rcases Prod.Lex.le_iff.1 h2 with h2' | ⟨h2', _⟩
    · exact h2'.le
    · exact le_of_eq h2'

private lemma weight_le_of_fiberProdOrder_le {ι₁ ι₂ C : Type*} [Fintype ι₁] [Fintype ι₂]
    {c₁ : ι₁ → C} {c₂ : ι₂ → C} [Fintype (FiberProdIdx c₁ c₂)]
    {m₁ : MonomialOrder ι₁} {m₂ : MonomialOrder ι₂}
    {a b : FiberProdIdx c₁ c₂ →₀ ℕ} (h : a ≼[fiberProdOrder m₁ m₂] b)
    (h1 : projFst a = projFst b) (h2 : projSnd a = projSnd b) :
    Finsupp.weight (fiberProdInvWeight (c₁ := c₁) (c₂ := c₂)) a ≤
      Finsupp.weight (fiberProdInvWeight (c₁ := c₁) (c₂ := c₂)) b := by
  have h' : fiberProdPhi (c₁ := c₁) (c₂ := c₂) m₁ m₂ a ≤
      fiberProdPhi (c₁ := c₁) (c₂ := c₂) m₁ m₂ b := Subtype.coe_le_coe.2 h
  rcases Prod.Lex.le_iff.1 h' with hlt | ⟨_, h2'⟩
  · exact absurd (congrArg m₁.toSyn h1) hlt.ne
  · rcases Prod.Lex.le_iff.1 h2' with hlt2 | ⟨_, h3⟩
    · exact absurd (congrArg m₂.toSyn h2) hlt2.ne
    · rcases Prod.Lex.le_iff.1 h3 with hlt3 | ⟨h3', _⟩
      · exact hlt3.le
      · exact h3'.le

private lemma swap_invWeight_lt {ι₁ ι₂ C : Type*} [Fintype ι₁] [Fintype ι₂]
    {c₁ : ι₁ → C} {c₂ : ι₂ → C} {q₁ q₂ : FiberProdIdx c₁ c₂}
    (hc : c₁ q₁.val.1 = c₁ q₂.val.1)
    (hi : (Fintype.equivFin ι₁ q₁.val.1).val < (Fintype.equivFin ι₁ q₂.val.1).val)
    (hj : (Fintype.equivFin ι₂ q₂.val.2).val < (Fintype.equivFin ι₂ q₁.val.2).val) :
    let p₁ : FiberProdIdx c₁ c₂ := ⟨(q₁.val.1, q₂.val.2), hc.trans q₂.property⟩
    let p₂ : FiberProdIdx c₁ c₂ := ⟨(q₂.val.1, q₁.val.2), hc.symm.trans q₁.property⟩
    Finsupp.weight (fiberProdInvWeight (c₁ := c₁) (c₂ := c₂))
        (Finsupp.single p₁ 1 + Finsupp.single p₂ 1) <
      Finsupp.weight (fiberProdInvWeight (c₁ := c₁) (c₂ := c₂))
        (Finsupp.single q₁ 1 + Finsupp.single q₂ 1) := by
  intro p₁ p₂
  simp only [map_add, Finsupp.weight_single, one_smul, fiberProdInvWeight]
  dsimp only [p₁, p₂]
  have ha₁ : (Fintype.equivFin ι₁ q₁.val.1).val < Fintype.card ι₁ :=
    (Fintype.equivFin ι₁ q₁.val.1).isLt
  have ha₂ : (Fintype.equivFin ι₁ q₂.val.1).val < Fintype.card ι₁ :=
    (Fintype.equivFin ι₁ q₂.val.1).isLt
  have hb₁ : (Fintype.equivFin ι₂ q₁.val.2).val < Fintype.card ι₂ :=
    (Fintype.equivFin ι₂ q₁.val.2).isLt
  have hb₂ : (Fintype.equivFin ι₂ q₂.val.2).val < Fintype.card ι₂ :=
    (Fintype.equivFin ι₂ q₂.val.2).isLt
  have hbound : ∀ x y : ℕ, x < Fintype.card ι₁ → y < Fintype.card ι₂ →
      x * y ≤ (Fintype.card ι₁ + 1) * (Fintype.card ι₂ + 1) := fun x y hx hy ↦ by nlinarith
  have h1 := hbound _ _ ha₁ hb₂
  have h2 := hbound _ _ ha₂ hb₁
  have h3 := hbound _ _ ha₁ hb₁
  have h4 := hbound _ _ ha₂ hb₂
  set a₁ := (Fintype.equivFin ι₁ q₁.val.1).val
  set a₂ := (Fintype.equivFin ι₁ q₂.val.1).val
  set b₁ := (Fintype.equivFin ι₂ q₁.val.2).val
  set b₂ := (Fintype.equivFin ι₂ q₂.val.2).val
  set da := a₂ - a₁
  set db := b₁ - b₂
  have ha2 : a₂ = a₁ + da := (Nat.add_sub_of_le (le_of_lt hi)).symm
  have hb1 : b₁ = b₂ + db := (Nat.add_sub_of_le (le_of_lt hj)).symm
  have hmul : 1 ≤ da * db := Nat.mul_pos (Nat.sub_pos_of_lt hi) (Nat.sub_pos_of_lt hj)
  have hid : a₁ * b₂ + a₂ * b₁ = a₁ * b₁ + a₂ * b₂ + da * db := by
    rw [ha2, hb1]; ring
  have hidZ : (a₁ * b₂ + a₂ * b₁ : ℤ) = (a₁ * b₁ + a₂ * b₂ : ℤ) + (da * db : ℤ) := by
    exact_mod_cast hid
  have hmulZ : (1 : ℤ) ≤ (da * db : ℤ) := by exact_mod_cast hmul
  zify [h1, h2, h3, h4]
  change (((Fintype.card ι₁ + 1) * (Fintype.card ι₂ + 1) : ℤ) - (a₁ * b₂ : ℤ)) +
      (((Fintype.card ι₁ + 1) * (Fintype.card ι₂ + 1) : ℤ) - (a₂ * b₁ : ℤ)) <
    (((Fintype.card ι₁ + 1) * (Fintype.card ι₂ + 1) : ℤ) - (a₁ * b₁ : ℤ)) +
      (((Fintype.card ι₁ + 1) * (Fintype.card ι₂ + 1) : ℤ) - (a₂ * b₂ : ℤ))
  linarith

private def IsFiberSorted {ι₁ ι₂ C : Type*} [Fintype ι₁] [Fintype ι₂]
    {c₁ : ι₁ → C} {c₂ : ι₂ → C} (u : FiberProdIdx c₁ c₂ →₀ ℕ) : Prop :=
  ∀ q₁ ∈ u.support, ∀ q₂ ∈ u.support, c₁ q₁.val.1 = c₁ q₂.val.1 →
    (Fintype.equivFin ι₁ q₁.val.1).val < (Fintype.equivFin ι₁ q₂.val.1).val →
    (Fintype.equivFin ι₂ q₁.val.2).val ≤ (Fintype.equivFin ι₂ q₂.val.2).val

private lemma eq_of_isFiberSorted_of_proj_eq {ι₁ ι₂ C : Type*} [Fintype ι₁] [Fintype ι₂]
    {c₁ : ι₁ → C} {c₂ : ι₂ → C} :
    ∀ n : ℕ, ∀ u v : FiberProdIdx c₁ c₂ →₀ ℕ,
      u.sum (fun _ k ↦ k) = n → IsFiberSorted u → IsFiberSorted v →
      projFst u = projFst v → projSnd u = projSnd v → u = v := by
  classical
  intro n
  induction n with
  | zero =>
    intro u v hu _ _ h1 _
    have hv : v.sum (fun _ k ↦ k) = 0 := by
      have := congrArg (fun f : ι₁ →₀ ℕ ↦ f.sum (fun _ k ↦ k)) h1
      rw [sum_projFst, sum_projFst] at this; omega
    rw [(sum_eq_zero_iff u).mp hu, (sum_eq_zero_iff v).mp hv]
  | succ n ih =>
    intro u v hu hsu hsv h1 h2
    have hune : u ≠ 0 := by intro h0; subst h0; simp at hu
    have hsupp1 : (projFst u).support.Nonempty := by
      obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr hune
      exact ⟨p.val.1, Finsupp.mem_support_iff.mpr (mapDomain_pos_of_mem_support _ u hp).ne'⟩
    obtain ⟨i₁, hi₁_mem, hi₁_min⟩ := Finset.exists_min_image (projFst u).support
      (fun i ↦ (Fintype.equivFin ι₁ i).val) hsupp1
    have hi₁_pos_u : 0 < (projFst u) i₁ :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₁_mem)
    have hi₁_pos_v : 0 < (projFst v) i₁ := h1 ▸ hi₁_pos_u
    obtain ⟨qu, hqu_supp, hqu_fst⟩ :=
      exists_mem_support_of_mapDomain_pos (fun q : FiberProdIdx c₁ c₂ ↦ q.val.1) u i₁ hi₁_pos_u
    obtain ⟨qv, hqv_supp, hqv_fst⟩ :=
      exists_mem_support_of_mapDomain_pos (fun q : FiberProdIdx c₁ c₂ ↦ q.val.1) v i₁ hi₁_pos_v
    let fibJ : Finset ι₂ := (projSnd u).support.filter (fun j ↦ c₂ j = c₁ i₁)
    have hfibJ_ne : fibJ.Nonempty := by
      refine ⟨qu.val.2, Finset.mem_filter.mpr ⟨?_, qu.property.symm.trans (congrArg c₁ hqu_fst)⟩⟩
      exact Finsupp.mem_support_iff.mpr (mapDomain_pos_of_mem_support _ u hqu_supp).ne'
    obtain ⟨j₁, hj₁_mem, hj₁_min⟩ := Finset.exists_min_image fibJ
      (fun j ↦ (Fintype.equivFin ι₂ j).val) hfibJ_ne
    have hj₁_c : c₂ j₁ = c₁ i₁ := (Finset.mem_filter.mp hj₁_mem).2
    let p₁ : FiberProdIdx c₁ c₂ := ⟨(i₁, j₁), hj₁_c.symm⟩
    have hp₁_u : p₁ ∈ u.support := by
      have hj₁_pos_u : 0 < (projSnd u) j₁ :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hj₁_mem).1)
      obtain ⟨ru, hru_supp, hru_snd⟩ :=
        exists_mem_support_of_mapDomain_pos (fun q : FiberProdIdx c₁ c₂ ↦ q.val.2) u j₁ hj₁_pos_u
      have hru_fst_mem : ru.val.1 ∈ (projFst u).support :=
        Finsupp.mem_support_iff.mpr (mapDomain_pos_of_mem_support _ u hru_supp).ne'
      have hqu_snd_fib : qu.val.2 ∈ fibJ := Finset.mem_filter.mpr
        ⟨Finsupp.mem_support_iff.mpr (mapDomain_pos_of_mem_support _ u hqu_supp).ne',
          qu.property.symm.trans (congrArg c₁ hqu_fst)⟩
      have hle_i : (Fintype.equivFin ι₁ i₁).val ≤ (Fintype.equivFin ι₁ ru.val.1).val :=
        hi₁_min ru.val.1 hru_fst_mem
      have hle_j : (Fintype.equivFin ι₂ j₁).val ≤ (Fintype.equivFin ι₂ qu.val.2).val :=
        hj₁_min qu.val.2 hqu_snd_fib
      rcases lt_or_eq_of_le hle_i with hlt_i | heq_i
      · have hc_eq : c₁ qu.val.1 = c₁ ru.val.1 :=
          (congrArg c₁ hqu_fst).trans
            (hj₁_c.symm.trans ((congrArg c₂ hru_snd).symm.trans ru.property.symm))
        have hle_j2 := hsu qu hqu_supp ru hru_supp hc_eq (hqu_fst.symm ▸ hlt_i)
        have hj_eq : qu.val.2 = j₁ := (Fintype.equivFin ι₂).injective
          (Fin.ext (le_antisymm (hru_snd ▸ hle_j2) hle_j))
        have hqu_eq : qu = p₁ := Subtype.ext (Prod.ext hqu_fst hj_eq)
        rwa [← hqu_eq]
      · have hi_eq : ru.val.1 = i₁ := (Fintype.equivFin ι₁).injective (Fin.ext heq_i.symm)
        have hru_eq : ru = p₁ := Subtype.ext (Prod.ext hi_eq hru_snd)
        rwa [← hru_eq]
    have hp₁_v : p₁ ∈ v.support := by
      have hj₁_pos_v : 0 < (projSnd v) j₁ := by
        rw [← h2]
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hj₁_mem).1)
      obtain ⟨rv, hrv_supp, hrv_snd⟩ :=
        exists_mem_support_of_mapDomain_pos (fun q : FiberProdIdx c₁ c₂ ↦ q.val.2) v j₁ hj₁_pos_v
      have hrv_fst_mem : rv.val.1 ∈ (projFst u).support := by
        rw [h1]
        exact Finsupp.mem_support_iff.mpr (mapDomain_pos_of_mem_support _ v hrv_supp).ne'
      have hqv_snd_fib : qv.val.2 ∈ fibJ := Finset.mem_filter.mpr
        ⟨by
          rw [h2]
          exact Finsupp.mem_support_iff.mpr (mapDomain_pos_of_mem_support _ v hqv_supp).ne',
          qv.property.symm.trans (congrArg c₁ hqv_fst)⟩
      have hle_i : (Fintype.equivFin ι₁ i₁).val ≤ (Fintype.equivFin ι₁ rv.val.1).val :=
        hi₁_min rv.val.1 hrv_fst_mem
      have hle_j : (Fintype.equivFin ι₂ j₁).val ≤ (Fintype.equivFin ι₂ qv.val.2).val :=
        hj₁_min qv.val.2 hqv_snd_fib
      rcases lt_or_eq_of_le hle_i with hlt_i | heq_i
      · have hc_eq : c₁ qv.val.1 = c₁ rv.val.1 :=
          (congrArg c₁ hqv_fst).trans
            (hj₁_c.symm.trans ((congrArg c₂ hrv_snd).symm.trans rv.property.symm))
        have hle_j2 := hsv qv hqv_supp rv hrv_supp hc_eq (hqv_fst.symm ▸ hlt_i)
        have hj_eq : qv.val.2 = j₁ := (Fintype.equivFin ι₂).injective
          (Fin.ext (le_antisymm (hrv_snd ▸ hle_j2) hle_j))
        have hqv_eq : qv = p₁ := Subtype.ext (Prod.ext hqv_fst hj_eq)
        rwa [← hqv_eq]
      · have hi_eq : rv.val.1 = i₁ := (Fintype.equivFin ι₁).injective (Fin.ext heq_i.symm)
        have hrv_eq : rv = p₁ := Subtype.ext (Prod.ext hi_eq hrv_snd)
        rwa [← hrv_eq]
    have hu_p₁ : 0 < u p₁ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp₁_u)
    have hv_p₁ : 0 < v p₁ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp₁_v)
    have hu_eq : u = (u - Finsupp.single p₁ 1) + Finsupp.single p₁ 1 :=
      (finsupp_sub_single_add u hu_p₁).symm
    have hv_eq : v = (v - Finsupp.single p₁ 1) + Finsupp.single p₁ 1 :=
      (finsupp_sub_single_add v hv_p₁).symm
    have hsub_supp : ∀ w : FiberProdIdx c₁ c₂ →₀ ℕ,
        (w - Finsupp.single p₁ 1).support ⊆ w.support := by
      intro w q hq
      rw [Finsupp.mem_support_iff] at hq ⊢
      rw [Finsupp.tsub_apply] at hq
      omega
    have hu'_sum : (u - Finsupp.single p₁ 1).sum (fun _ k ↦ k) = n := by
      have := congrArg (fun f : FiberProdIdx c₁ c₂ →₀ ℕ ↦ f.sum (fun _ k ↦ k)) hu_eq
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl] at this; omega
    have h1' : projFst (u - Finsupp.single p₁ 1) = projFst (v - Finsupp.single p₁ 1) := by
      rw [hu_eq, hv_eq, projFst_add, projFst_add] at h1; exact add_right_cancel h1
    have h2' : projSnd (u - Finsupp.single p₁ 1) = projSnd (v - Finsupp.single p₁ 1) := by
      rw [hu_eq, hv_eq, projSnd_add, projSnd_add] at h2; exact add_right_cancel h2
    rw [hu_eq, hv_eq, ih _ _ hu'_sum
      (fun a ha b hb hc hlt ↦ hsu a (hsub_supp u ha) b (hsub_supp u hb) hc hlt)
      (fun a ha b hb hc hlt ↦ hsv a (hsub_supp v ha) b (hsub_supp v hb) hc hlt) h1' h2']

private lemma weight_lt_of_isFiberSorted {ι₁ ι₂ C : Type*} [Fintype ι₁] [Fintype ι₂]
    {c₁ : ι₁ → C} {c₂ : ι₂ → C} {u v : FiberProdIdx c₁ c₂ →₀ ℕ}
    (hsu : IsFiberSorted u) (h1 : projFst v = projFst u) (h2 : projSnd v = projSnd u)
    (hne : v ≠ u) :
    Finsupp.weight (fiberProdInvWeight (c₁ := c₁) (c₂ := c₂)) u <
      Finsupp.weight (fiberProdInvWeight (c₁ := c₁) (c₂ := c₂)) v := by
  classical
  let σ := FiberProdIdx c₁ c₂
  let N := u.sum (fun _ k ↦ k)
  let toFinsupp (f : σ → Fin (N + 1)) : σ →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun p ↦ (f p).val)
  let cand : Finset (σ →₀ ℕ) :=
    (Finset.univ.image toFinsupp).filter (fun w ↦ projFst w = projFst u ∧ projSnd w = projSnd u)
  have hmem_cand : ∀ w : σ →₀ ℕ, projFst w = projFst u → projSnd w = projSnd u → w ∈ cand := by
    intro w hw1 hw2
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ?_, hw1, hw2⟩
    have hw_sum : w.sum (fun _ k ↦ k) = N := by
      have := congrArg (fun f : ι₁ →₀ ℕ ↦ f.sum (fun _ k ↦ k)) hw1
      rw [sum_projFst, sum_projFst] at this; exact this
    refine ⟨fun p ↦ ⟨w p, Nat.lt_succ_of_le ?_⟩, Finset.mem_univ _, ?_⟩
    · by_cases hp : w p = 0
      · omega
      · exact hw_sum ▸
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hp)
    · ext p; simp [toFinsupp]
  obtain ⟨wStar, hwStar_mem, hwStar_min⟩ := Finset.exists_min_image cand
    (fun w ↦ Finsupp.weight (fiberProdInvWeight (c₁ := c₁) (c₂ := c₂)) w)
    ⟨u, hmem_cand u rfl rfl⟩
  obtain ⟨-, hwStar1, hwStar2⟩ := Finset.mem_filter.mp hwStar_mem
  have hwStar_sorted : IsFiberSorted wStar := by
    intro q₁ hq₁ q₂ hq₂ hc hi
    by_contra! hj
    have hq_ne : q₁ ≠ q₂ := fun h ↦ by subst h; exact Nat.lt_irrefl _ hi
    let uq : σ →₀ ℕ := Finsupp.single q₁ 1 + Finsupp.single q₂ 1
    let p₁ : σ := ⟨(q₁.val.1, q₂.val.2), hc.trans q₂.property⟩
    let p₂ : σ := ⟨(q₂.val.1, q₁.val.2), hc.symm.trans q₁.property⟩
    let up : σ →₀ ℕ := Finsupp.single p₁ 1 + Finsupp.single p₂ 1
    have huq_le : uq ≤ wStar := by
      intro p
      have h1_pos : 0 < wStar q₁ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq₁)
      have h2_pos : 0 < wStar q₂ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq₂)
      by_cases hp1 : p = q₁
      · subst hp1; simp [uq, Finsupp.single_eq_of_ne hq_ne]; omega
      · by_cases hp2 : p = q₂
        · subst hp2; simp [uq, Finsupp.single_eq_of_ne hq_ne.symm]; omega
        · simp [uq, hp1, hp2]
    let wNext := wStar - uq + up
    have hwNext_eq : wNext + uq = wStar + up := by
      dsimp only [wNext]
      rw [add_right_comm, tsub_add_cancel_of_le huq_le]
    have hwNext1 : projFst wNext = projFst u := by
      have hpq1 : projFst up = projFst uq := by
        dsimp only [up, uq]
        rw [projFst_add, projFst_add]
        simp [projFst, p₁, p₂]
      have h : projFst wNext + projFst uq = projFst wStar + projFst uq := by
        calc projFst wNext + projFst uq = projFst (wNext + uq) := (projFst_add _ _).symm
          _ = projFst (wStar + up) := congrArg projFst hwNext_eq
          _ = projFst wStar + projFst up := projFst_add _ _
          _ = projFst wStar + projFst uq := by rw [hpq1]
      exact (add_right_cancel h).trans hwStar1
    have hwNext2 : projSnd wNext = projSnd u := by
      have hpq2 : projSnd up = projSnd uq := by
        dsimp only [up, uq]
        rw [projSnd_add, projSnd_add]
        simp only [projSnd, Finsupp.mapDomain_single, p₁, p₂]
        rw [add_comm]
      have h : projSnd wNext + projSnd uq = projSnd wStar + projSnd uq := by
        calc projSnd wNext + projSnd uq = projSnd (wNext + uq) := (projSnd_add _ _).symm
          _ = projSnd (wStar + up) := congrArg projSnd hwNext_eq
          _ = projSnd wStar + projSnd up := projSnd_add _ _
          _ = projSnd wStar + projSnd uq := by rw [hpq2]
      exact (add_right_cancel h).trans hwStar2
    have hw_lt : Finsupp.weight (fiberProdInvWeight (c₁ := c₁) (c₂ := c₂)) wNext <
        Finsupp.weight (fiberProdInvWeight (c₁ := c₁) (c₂ := c₂)) wStar := by
      have h := congrArg (Finsupp.weight (fiberProdInvWeight (c₁ := c₁) (c₂ := c₂))) hwNext_eq
      simp only [map_add] at h
      dsimp only [uq, up, p₁, p₂] at h
      have hswap := swap_invWeight_lt (c₁ := c₁) (c₂ := c₂) hc hi hj
      omega
    exact not_lt_of_ge (hwStar_min wNext (hmem_cand wNext hwNext1 hwNext2)) hw_lt
  have hwStar_eq_u : wStar = u :=
    eq_of_isFiberSorted_of_proj_eq N wStar u
      (by have := congrArg (fun f : ι₁ →₀ ℕ ↦ f.sum (fun _ k ↦ k)) hwStar1
          rw [sum_projFst, sum_projFst] at this; exact this)
      hwStar_sorted hsu hwStar1 hwStar2
  by_contra! hv_le
  have hv_min : ∀ y ∈ cand,
      Finsupp.weight (fiberProdInvWeight (c₁ := c₁) (c₂ := c₂)) v ≤
        Finsupp.weight (fiberProdInvWeight (c₁ := c₁) (c₂ := c₂)) y :=
    fun y hy ↦ hv_le.trans (hwStar_eq_u ▸ hwStar_min y hy)
  -- Re-applying the exact same argument with `v` as minimizer would force `v = u`, contradiction.
  have hv_sorted : IsFiberSorted v := by
    intro q₁ hq₁ q₂ hq₂ hc hi
    by_contra! hj
    have hq_ne : q₁ ≠ q₂ := fun h ↦ by subst h; exact Nat.lt_irrefl _ hi
    let uq : σ →₀ ℕ := Finsupp.single q₁ 1 + Finsupp.single q₂ 1
    let p₁ : σ := ⟨(q₁.val.1, q₂.val.2), hc.trans q₂.property⟩
    let p₂ : σ := ⟨(q₂.val.1, q₁.val.2), hc.symm.trans q₁.property⟩
    let up : σ →₀ ℕ := Finsupp.single p₁ 1 + Finsupp.single p₂ 1
    have huq_le : uq ≤ v := by
      intro p
      have h1_pos : 0 < v q₁ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq₁)
      have h2_pos : 0 < v q₂ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq₂)
      by_cases hp1 : p = q₁
      · subst hp1; simp [uq, Finsupp.single_eq_of_ne hq_ne]; omega
      · by_cases hp2 : p = q₂
        · subst hp2; simp [uq, Finsupp.single_eq_of_ne hq_ne.symm]; omega
        · simp [uq, hp1, hp2]
    let vNext := v - uq + up
    have hvNext_eq : vNext + uq = v + up := by
      dsimp only [vNext]
      rw [add_right_comm, tsub_add_cancel_of_le huq_le]
    have hvNext1 : projFst vNext = projFst u := by
      have hpq1 : projFst up = projFst uq := by
        dsimp only [up, uq]
        rw [projFst_add, projFst_add]
        simp [projFst, p₁, p₂]
      have h : projFst vNext + projFst uq = projFst v + projFst uq := by
        calc projFst vNext + projFst uq = projFst (vNext + uq) := (projFst_add _ _).symm
          _ = projFst (v + up) := congrArg projFst hvNext_eq
          _ = projFst v + projFst up := projFst_add _ _
          _ = projFst v + projFst uq := by rw [hpq1]
      exact (add_right_cancel h).trans h1
    have hvNext2 : projSnd vNext = projSnd u := by
      have hpq2 : projSnd up = projSnd uq := by
        dsimp only [up, uq]
        rw [projSnd_add, projSnd_add]
        simp only [projSnd, Finsupp.mapDomain_single, p₁, p₂]
        rw [add_comm]
      have h : projSnd vNext + projSnd uq = projSnd v + projSnd uq := by
        calc projSnd vNext + projSnd uq = projSnd (vNext + uq) := (projSnd_add _ _).symm
          _ = projSnd (v + up) := congrArg projSnd hvNext_eq
          _ = projSnd v + projSnd up := projSnd_add _ _
          _ = projSnd v + projSnd uq := by rw [hpq2]
      exact (add_right_cancel h).trans h2
    have hw_lt : Finsupp.weight (fiberProdInvWeight (c₁ := c₁) (c₂ := c₂)) vNext <
        Finsupp.weight (fiberProdInvWeight (c₁ := c₁) (c₂ := c₂)) v := by
      have h := congrArg (Finsupp.weight (fiberProdInvWeight (c₁ := c₁) (c₂ := c₂))) hvNext_eq
      simp only [map_add] at h
      dsimp only [uq, up, p₁, p₂] at h
      have hswap := swap_invWeight_lt (c₁ := c₁) (c₂ := c₂) hc hi hj
      omega
    exact not_lt_of_ge (hv_min vNext (hmem_cand vNext hvNext1 hvNext2)) hw_lt
  exact hne (eq_of_isFiberSorted_of_proj_eq N v u
    (by have := congrArg (fun f : ι₁ →₀ ℕ ↦ f.sum (fun _ k ↦ k)) h1
        rw [sum_projFst, sum_projFst] at this; exact this)
    hv_sorted hsu h1 h2)

private lemma exists_binomial_of_mem_toricIdeal {ι M C K : Type*} [AddCommMonoid M] [Field K]
    {a : ι → M} {c : ι → C} {π : M →+ (C →₀ ℕ)} (hπ : ∀ i, π (a i) = Finsupp.single (c i) 1)
    {m : MonomialOrder ι} {g : MvPolynomial ι K} (hgI : g ∈ toricIdeal K a) (hg0 : g ≠ 0) :
    ∃ w : ι →₀ ℕ, w ≠ m.degree g ∧ w ≺[m] m.degree g ∧
      Finsupp.linearCombination ℕ a w = Finsupp.linearCombination ℕ a (m.degree g) ∧
      w.sum (fun _ k ↦ k) = (m.degree g).sum (fun _ k ↦ k) := by
  classical
  let d₀ := m.degree g
  have hd₀_supp : d₀ ∈ g.support := m.degree_mem_support hg0
  have hd₀_coeff : g.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hd₀_supp
  let y₀ := Finsupp.linearCombination ℕ a d₀
  have hfib_zero : ∑ w ∈ g.support with Finsupp.linearCombination ℕ a w = y₀, g.coeff w = 0 :=
    mem_toricIdeal_iff_sum_coeff_eq_zero.mp hgI d₀
  have hex : ∃ w ∈ g.support.filter (fun w ↦ Finsupp.linearCombination ℕ a w = y₀), w ≠ d₀ := by
    by_contra! hall
    have hsub : g.support.filter (fun w ↦ Finsupp.linearCombination ℕ a w = y₀) = {d₀} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_singleton] at hall ⊢
      exact ⟨fun hw ↦ hall w hw, fun hw ↦ hw ▸ ⟨hd₀_supp, rfl⟩⟩
    rw [hsub, Finset.sum_singleton] at hfib_zero
    exact hd₀_coeff hfib_zero
  obtain ⟨w, hw_filt, hw_ne⟩ := hex
  obtain ⟨hw_supp, hw_lin⟩ := Finset.mem_filter.mp hw_filt
  refine ⟨w, hw_ne, lt_of_le_of_ne (m.le_degree hw_supp) (m.toSyn.injective.ne hw_ne), hw_lin, ?_⟩
  exact sum_eq_of_linearCombination_eq hπ hw_lin

private lemma monomial_sub_monomial_ne_zero_of_lt {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {u v : σ →₀ ℕ} (h : v ≺[m] u) :
    monomial u (1 : K) - monomial v 1 ≠ 0 := by
  classical
  intro h0
  have huv : u ≠ v := fun heq ↦ by subst heq; exact lt_irrefl _ h
  have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff u) h0
  simp only [AddMonoidAlgebra.coeff_sub, FunLike.coe_sub, Pi.sub_apply, coeff_monomial,
    ↓reduceIte, huv, AddMonoidAlgebra.coeff_zero] at hc
  norm_num at hc

private lemma degree_monomial_sub_monomial_of_lt {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {u v : σ →₀ ℕ} (h : v ≺[m] u) :
    m.degree (monomial u (1 : K) - monomial v 1) = u := by
  classical
  have huv : u ≠ v := fun heq ↦ by subst heq; exact lt_irrefl _ h
  refine m.toSyn.injective (le_antisymm (m.degree_le_iff.2 fun c hc ↦ ?_) (m.le_degree ?_))
  · rcases Finset.mem_union.1 (support_sub σ _ _ hc) with hc' | hc'
    · rw [Finset.mem_singleton.1 (support_monomial_subset hc')]
    · rw [Finset.mem_singleton.1 (support_monomial_subset hc')]; exact h.le
  · simp only [mem_support_iff, AddMonoidAlgebra.coeff_sub, FunLike.coe_sub, Pi.sub_apply,
      coeff_monomial, ↓reduceIte, huv]
    norm_num

private lemma totalDegree_monomial_sub_monomial_le {σ K : Type*} [Field K]
    {u v : σ →₀ ℕ} {d : ℕ} (hu : u.sum (fun _ k ↦ k) ≤ d) (hv : v.sum (fun _ k ↦ k) ≤ d) :
    (monomial u (1 : K) - monomial v 1).totalDegree ≤ d := by
  classical
  refine Finset.sup_le fun c hc ↦ ?_
  rcases Finset.mem_union.1 (support_sub σ _ _ hc) with hc' | hc'
  · rw [Finset.mem_singleton.1 (support_monomial_subset hc')]; exact hu
  · rw [Finset.mem_singleton.1 (support_monomial_subset hc')]; exact hv

private def swapFiberProdIdx {ι₁ ι₂ C : Type*} {c₁ : ι₁ → C} {c₂ : ι₂ → C} :
    FiberProdIdx c₁ c₂ ≃ FiberProdIdx c₂ c₁ where
  toFun p := ⟨(p.val.2, p.val.1), p.property.symm⟩
  invFun q := ⟨(q.val.2, q.val.1), q.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma exists_le_projSnd_eq {ι₁ ι₂ C : Type*} {c₁ : ι₁ → C} {c₂ : ι₂ → C}
    (d₂ : ι₂ →₀ ℕ) (u : FiberProdIdx c₁ c₂ →₀ ℕ) (hle : d₂ ≤ projSnd u) :
    ∃ z₂ : FiberProdIdx c₁ c₂ →₀ ℕ, z₂ ≤ u ∧ projSnd z₂ = d₂ := by
  have hle' : d₂ ≤ projFst (u.mapDomain swapFiberProdIdx) := by
    rw [projFst, ← Finsupp.mapDomain_comp]; exact hle
  obtain ⟨z', hz'le, hz'proj⟩ := exists_le_projFst_eq _ d₂ _ rfl hle'
  refine ⟨z'.mapDomain swapFiberProdIdx, ?_, ?_⟩
  · intro p
    have h1 : (z'.mapDomain swapFiberProdIdx) (swapFiberProdIdx (swapFiberProdIdx p)) =
        z' (swapFiberProdIdx p) :=
      Finsupp.mapDomain_apply_of_injective swapFiberProdIdx.injective z' (swapFiberProdIdx p)
    have h2 : (u.mapDomain swapFiberProdIdx) (swapFiberProdIdx p) = u p :=
      Finsupp.mapDomain_apply_of_injective swapFiberProdIdx.injective u p
    change (z'.mapDomain swapFiberProdIdx) (swapFiberProdIdx (swapFiberProdIdx p)) ≤ u p
    rw [h1, ← h2]
    exact hz'le (swapFiberProdIdx p)
  · rw [projSnd, ← Finsupp.mapDomain_comp]
    exact hz'proj

private lemma isHomogeneous_monomial_sub_monomial {σ K : Type*} [CommRing K]
    {u v : σ →₀ ℕ} {n : ℕ} (hu : u.sum (fun _ k ↦ k) = n) (hv : v.sum (fun _ k ↦ k) = n) :
    (monomial u (1 : K) - monomial v 1).IsHomogeneous n :=
  (isHomogeneous_monomial 1 hu).sub (isHomogeneous_monomial 1 hv)

private lemma fiberProdGroebnerCore
    {K ι₁ ι₂ M₁ M₂ C : Type*} [Field K] [AddCommMonoid M₁] [AddCommMonoid M₂]
    [Fintype ι₁] [Fintype ι₂]
    {a₁ : ι₁ → M₁} {a₂ : ι₂ → M₂} {c₁ : ι₁ → C} {c₂ : ι₂ → C} [Fintype (FiberProdIdx c₁ c₂)]
    {π₁ : M₁ →+ (C →₀ ℕ)} {π₂ : M₂ →+ (C →₀ ℕ)}
    (hπ₁ : ∀ i, π₁ (a₁ i) = Finsupp.single (c₁ i) 1)
    (hπ₂ : ∀ j, π₂ (a₂ j) = Finsupp.single (c₂ j) 1)
    {d : ℕ} (hd : 2 ≤ d)
    {m₁ : MonomialOrder ι₁} {G₁ : Finset (MvPolynomial ι₁ K)}
    (hG₁ : m₁.IsGroebnerBasis (G₁ : Set (MvPolynomial ι₁ K)) (toricIdeal K a₁))
    (hd₁ : ∀ g ∈ G₁, g ≠ 0 → g.totalDegree ≤ d)
    {m₂ : MonomialOrder ι₂} {G₂ : Finset (MvPolynomial ι₂ K)}
    (hG₂ : m₂.IsGroebnerBasis (G₂ : Set (MvPolynomial ι₂ K)) (toricIdeal K a₂))
    (hd₂ : ∀ g ∈ G₂, g ≠ 0 → g.totalDegree ≤ d) :
    ∃ (G : Finset (MvPolynomial (FiberProdIdx c₁ c₂) K)),
      (fiberProdOrder (c₁ := c₁) (c₂ := c₂) m₁ m₂).IsGroebnerBasis
        (G : Set (MvPolynomial (FiberProdIdx c₁ c₂) K))
        (toricIdeal K (fiberProdConfig a₁ a₂ c₁ c₂)) ∧
      (∀ g ∈ G, g ≠ 0 → g.totalDegree ≤ d) ∧
      ((∀ g₁ ∈ G₁, g₁ ≠ 0 → g₁.IsHomogeneous 2) →
        (∀ g₂ ∈ G₂, g₂ ≠ 0 → g₂.IsHomogeneous 2) →
        ∀ g ∈ G, g ≠ 0 → g.IsHomogeneous 2) := by
  classical
  let σ := FiberProdIdx c₁ c₂
  let m := fiberProdOrder (c₁ := c₁) (c₂ := c₂) m₁ m₂
  let N := d
  let toFinsupp (f : σ → Fin (N + 1)) : σ →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun p ↦ (f p).val)
  let boundedExps : Finset (σ →₀ ℕ) :=
    (Finset.univ.image toFinsupp).filter (fun z ↦ z.sum (fun _ k ↦ k) ≤ d)
  have hmem_boundedExps : ∀ z : σ →₀ ℕ, z.sum (fun _ k ↦ k) ≤ d → z ∈ boundedExps := by
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ?_, hz⟩
    refine ⟨fun p ↦ ⟨z p, Nat.lt_succ_of_le ?_⟩, Finset.mem_univ _, ?_⟩
    · by_cases hp : z p = 0
      · omega
      · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hp)).trans hz
    · ext p; simp [toFinsupp]
  -- 1. Lifted binomials from `G₁`
  have hex_lift₁ : ∀ g₁ ∈ G₁.filter (· ≠ 0),
      ∀ z₁ ∈ boundedExps.filter (fun z ↦ projFst z = m₁.degree g₁),
      ∃ z₂ : σ →₀ ℕ,
        monomial z₁ (1 : K) - monomial z₂ 1 ∈ toricIdeal K (fiberProdConfig a₁ a₂ c₁ c₂) ∧
        z₂ ≺[m] z₁ ∧
        z₂.sum (fun _ k ↦ k) = z₁.sum (fun _ k ↦ k) ∧
        (monomial z₁ (1 : K) - monomial z₂ 1).totalDegree ≤ d := by
    intro g₁ hg₁ z₁ hz₁
    obtain ⟨hg₁G, hg₁0⟩ := Finset.mem_filter.mp hg₁
    obtain ⟨hz₁B, hz₁_proj⟩ := Finset.mem_filter.mp hz₁
    obtain ⟨w₁, hw₁_ne, hw₁_lt, hw₁_lin, hw₁_sum⟩ :=
      exists_binomial_of_mem_toricIdeal hπ₁ (hG₁.subset hg₁G) hg₁0
    have hmap_w₁ : w₁.mapDomain c₁ = (projSnd z₁).mapDomain c₂ := by
      rw [mapDomain_color_eq hπ₁ w₁, hw₁_lin, ← mapDomain_color_eq hπ₁ (m₁.degree g₁),
        ← hz₁_proj, mapDomain_proj_color_eq]
    obtain ⟨z₂, hz₂_proj1, hz₂_proj2⟩ :=
      exists_pairing_of_mapDomain_eq _ w₁ (projSnd z₁) rfl hmap_w₁
    have hlin_fp : Finsupp.linearCombination ℕ (fiberProdConfig a₁ a₂ c₁ c₂) z₁ =
        Finsupp.linearCombination ℕ (fiberProdConfig a₁ a₂ c₁ c₂) z₂ := by
      ext
      · rw [linearCombination_fiberProdConfig_fst, linearCombination_fiberProdConfig_fst,
          hz₁_proj, hz₂_proj1, hw₁_lin]
      · rw [linearCombination_fiberProdConfig_snd, linearCombination_fiberProdConfig_snd,
          hz₂_proj2]
    have hz₂_lt : z₂ ≺[m] z₁ :=
      fiberProdOrder_lt_of_projFst_lt (by rw [hz₂_proj1, hz₁_proj]; exact hw₁_lt)
    have hz₁_sum : z₁.sum (fun _ k ↦ k) ≤ d := (Finset.mem_filter.mp hz₁B).2
    have hz₂_sum_eq : z₂.sum (fun _ k ↦ k) = z₁.sum (fun _ k ↦ k) := by
      rw [← sum_projFst z₂, hz₂_proj1, hw₁_sum, ← hz₁_proj, sum_projFst]
    exact ⟨z₂, monomial_sub_monomial_mem_toricIdeal hlin_fp, hz₂_lt, hz₂_sum_eq,
      totalDegree_monomial_sub_monomial_le hz₁_sum (hz₂_sum_eq ▸ hz₁_sum)⟩
  -- 2. Lifted binomials from `G₂`
  have hex_lift₂ : ∀ g₂ ∈ G₂.filter (· ≠ 0),
      ∀ z₂ ∈ boundedExps.filter (fun z ↦ projSnd z = m₂.degree g₂),
      ∃ z₁ : σ →₀ ℕ,
        monomial z₂ (1 : K) - monomial z₁ 1 ∈ toricIdeal K (fiberProdConfig a₁ a₂ c₁ c₂) ∧
        z₁ ≺[m] z₂ ∧
        z₁.sum (fun _ k ↦ k) = z₂.sum (fun _ k ↦ k) ∧
        (monomial z₂ (1 : K) - monomial z₁ 1).totalDegree ≤ d := by
    intro g₂ hg₂ z₂ hz₂
    obtain ⟨hg₂G, hg₂0⟩ := Finset.mem_filter.mp hg₂
    obtain ⟨hz₂B, hz₂_proj⟩ := Finset.mem_filter.mp hz₂
    obtain ⟨w₂, hw₂_ne, hw₂_lt, hw₂_lin, hw₂_sum⟩ :=
      exists_binomial_of_mem_toricIdeal hπ₂ (hG₂.subset hg₂G) hg₂0
    have hmap_w₂ : (projFst z₂).mapDomain c₁ = w₂.mapDomain c₂ := by
      rw [mapDomain_proj_color_eq z₂, hz₂_proj, mapDomain_color_eq hπ₂ (m₂.degree g₂),
        ← hw₂_lin, ← mapDomain_color_eq hπ₂ w₂]
    obtain ⟨z₁, hz₁_proj1, hz₁_proj2⟩ :=
      exists_pairing_of_mapDomain_eq _ (projFst z₂) w₂ rfl hmap_w₂
    have hlin_fp : Finsupp.linearCombination ℕ (fiberProdConfig a₁ a₂ c₁ c₂) z₂ =
        Finsupp.linearCombination ℕ (fiberProdConfig a₁ a₂ c₁ c₂) z₁ := by
      ext
      · rw [linearCombination_fiberProdConfig_fst, linearCombination_fiberProdConfig_fst,
          hz₁_proj1]
      · rw [linearCombination_fiberProdConfig_snd, linearCombination_fiberProdConfig_snd,
          hz₂_proj, hz₁_proj2, hw₂_lin]
    have hz₁_lt : z₁ ≺[m] z₂ :=
      fiberProdOrder_lt_of_projSnd_lt hz₁_proj1 (by rw [hz₁_proj2, hz₂_proj]; exact hw₂_lt)
    have hz₂_sum : z₂.sum (fun _ k ↦ k) ≤ d := (Finset.mem_filter.mp hz₂B).2
    have hz₁_sum_eq : z₁.sum (fun _ k ↦ k) = z₂.sum (fun _ k ↦ k) := by
      rw [← sum_projSnd z₁, hz₁_proj2, hw₂_sum, ← hz₂_proj, sum_projSnd]
    exact ⟨z₁, monomial_sub_monomial_mem_toricIdeal hlin_fp, hz₁_lt, hz₁_sum_eq,
      totalDegree_monomial_sub_monomial_le hz₂_sum (hz₁_sum_eq ▸ hz₂_sum)⟩
  let G_lift₁ : Finset (MvPolynomial σ K) :=
    (G₁.filter (· ≠ 0)).attach.biUnion fun g₁ ↦
      (boundedExps.filter (fun z ↦ projFst z = m₁.degree g₁.val)).attach.image fun z₁ ↦
        monomial z₁.val (1 : K) -
          monomial (hex_lift₁ g₁.val g₁.property z₁.val z₁.property).choose 1
  let G_lift₂ : Finset (MvPolynomial σ K) :=
    (G₂.filter (· ≠ 0)).attach.biUnion fun g₂ ↦
      (boundedExps.filter (fun z ↦ projSnd z = m₂.degree g₂.val)).attach.image fun z₂ ↦
        monomial z₂.val (1 : K) -
          monomial (hex_lift₂ g₂.val g₂.property z₂.val z₂.property).choose 1
  -- 3. `2 × 2` fiber quadrics
  let swapPairs : Finset (σ × σ) :=
    (Finset.univ ×ˢ Finset.univ).filter fun pq ↦
      c₁ pq.1.val.1 = c₁ pq.2.val.1 ∧
      (Fintype.equivFin ι₁ pq.1.val.1).val < (Fintype.equivFin ι₁ pq.2.val.1).val ∧
      (Fintype.equivFin ι₂ pq.2.val.2).val < (Fintype.equivFin ι₂ pq.1.val.2).val
  let quadOfPair (pq : σ × σ) (hpq : pq ∈ swapPairs) : MvPolynomial σ K :=
    have hc : c₁ pq.1.val.1 = c₁ pq.2.val.1 := (Finset.mem_filter.mp hpq).2.1
    let p₁ : σ := ⟨(pq.1.val.1, pq.2.val.2), hc.trans pq.2.property⟩
    let p₂ : σ := ⟨(pq.2.val.1, pq.1.val.2), hc.symm.trans pq.1.property⟩
    monomial (Finsupp.single pq.1 1 + Finsupp.single pq.2 1) (1 : K) -
      monomial (Finsupp.single p₁ 1 + Finsupp.single p₂ 1) 1
  let G_quad : Finset (MvPolynomial σ K) :=
    swapPairs.attach.image fun pq ↦ quadOfPair pq.val pq.property
  let G : Finset (MvPolynomial σ K) := G_lift₁ ∪ G_lift₂ ∪ G_quad
  refine ⟨G, (m.isGroebnerBasis_iff_forall_exists_degree_le_degree
    fun _ _ hg0 ↦ m.isUnit_leadingCoeff.2 hg0).2 ⟨?_, ?_⟩, ?_, ?_⟩
  · -- `G ⊆ toricIdeal`
    intro g hg
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_union] at hg
    rcases hg with (hg₁ | hg₂) | hgq
    · simp only [G_lift₁, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
        Subtype.exists] at hg₁
      rcases hg₁ with ⟨g₁, hg₁, z₁, hz₁, rfl⟩
      exact (hex_lift₁ g₁ hg₁ z₁ hz₁).choose_spec.1
    · simp only [G_lift₂, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
        Subtype.exists] at hg₂
      rcases hg₂ with ⟨g₂, hg₂, z₂, hz₂, rfl⟩
      exact (hex_lift₂ g₂ hg₂ z₂ hz₂).choose_spec.1
    · simp only [G_quad, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hgq
      rcases hgq with ⟨pq, hpq, rfl⟩
      obtain ⟨-, hc, _, _⟩ := Finset.mem_filter.mp hpq
      refine monomial_sub_monomial_mem_toricIdeal ?_
      ext
      · simp [map_add, Finsupp.linearCombination_single, one_smul]
      · simp only [map_add, Finsupp.linearCombination_single, one_smul, Prod.snd_add,
          fiberProdConfig_snd]
        exact add_comm _ _
  · -- Leading monomial divisibility for every `p ∈ toricIdeal`, `p ≠ 0`
    intro p hpI hp0
    let u := m.degree p
    by_cases hsorted : IsFiberSorted u
    · -- `u` is fiber-sorted
      have hnot_both : ¬ (projFst u ∈ m₁.standardMonomials (toricIdeal K a₁) ∧
          projSnd u ∈ m₂.standardMonomials (toricIdeal K a₂)) := by
        rintro ⟨hstd1, hstd2⟩
        let y₁ := Finsupp.linearCombination ℕ a₁ (projFst u)
        let y₂ := Finsupp.linearCombination ℕ a₂ (projSnd u)
        have hfib_zero :
            ∑ v ∈ p.support with
              Finsupp.linearCombination ℕ (fiberProdConfig a₁ a₂ c₁ c₂) v = (y₁, y₂),
                p.coeff v = 0 := by
          have hy : Finsupp.linearCombination ℕ (fiberProdConfig a₁ a₂ c₁ c₂) u = (y₁, y₂) :=
            Prod.ext (linearCombination_fiberProdConfig_fst u)
              (linearCombination_fiberProdConfig_snd u)
          simpa only [hy] using mem_toricIdeal_iff_sum_coeff_eq_zero.mp hpI u
        have hu_mem_filt : u ∈ p.support.filter
            (fun v ↦
              Finsupp.linearCombination ℕ (fiberProdConfig a₁ a₂ c₁ c₂) v = (y₁, y₂)) := by
          refine Finset.mem_filter.mpr ⟨m.degree_mem_support hp0, ?_⟩
          ext
          · exact linearCombination_fiberProdConfig_fst u
          · exact linearCombination_fiberProdConfig_snd u
        have hex_v : ∃ v ∈ p.support.filter
            (fun v ↦
              Finsupp.linearCombination ℕ (fiberProdConfig a₁ a₂ c₁ c₂) v = (y₁, y₂)), v ≠ u := by
          by_contra! hall
          have hsub : p.support.filter
              (fun v ↦
                Finsupp.linearCombination ℕ (fiberProdConfig a₁ a₂ c₁ c₂) v = (y₁, y₂)) = {u} := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_singleton] at hall ⊢
            exact ⟨fun hv ↦ hall v hv, fun hv ↦ hv ▸ Finset.mem_filter.mp hu_mem_filt⟩
          rw [hsub, Finset.sum_singleton] at hfib_zero
          exact MvPolynomial.mem_support_iff.mp (m.degree_mem_support hp0) hfib_zero
        obtain ⟨v, hv_filt, hv_ne⟩ := hex_v
        obtain ⟨hv_supp, hv_lin⟩ := Finset.mem_filter.mp hv_filt
        have hv_le_u : v ≼[m] u := m.le_degree hv_supp
        have hv_lin1 : Finsupp.linearCombination ℕ a₁ (projFst v) = y₁ := by
          have := congrArg Prod.fst hv_lin
          rwa [linearCombination_fiberProdConfig_fst] at this
        have hv_lin2 : Finsupp.linearCombination ℕ a₂ (projSnd v) = y₂ := by
          have := congrArg Prod.snd hv_lin
          rwa [linearCombination_fiberProdConfig_snd] at this
        have hproj1_eq : projFst v = projFst u := by
          by_contra hne1
          have hlt1 : projFst v ≺[m₁] projFst u :=
            lt_of_le_of_ne (projFst_le_of_fiberProdOrder_le hv_le_u) (m₁.toSyn.injective.ne hne1)
          exact (m₁.mem_standardMonomials_iff.mp hstd1)
            (monomial (projFst u) (1 : K) - monomial (projFst v) 1)
            (monomial_sub_monomial_mem_toricIdeal hv_lin1.symm)
            (monomial_sub_monomial_ne_zero_of_lt hlt1)
            ((degree_monomial_sub_monomial_of_lt (K := K) hlt1).symm ▸ le_rfl)
        have hproj2_eq : projSnd v = projSnd u := by
          by_contra hne2
          have hlt2 : projSnd v ≺[m₂] projSnd u :=
            lt_of_le_of_ne (projSnd_le_of_fiberProdOrder_le hv_le_u hproj1_eq)
              (m₂.toSyn.injective.ne hne2)
          exact (m₂.mem_standardMonomials_iff.mp hstd2)
            (monomial (projSnd u) (1 : K) - monomial (projSnd v) 1)
            (monomial_sub_monomial_mem_toricIdeal hv_lin2.symm)
            (monomial_sub_monomial_ne_zero_of_lt hlt2)
            ((degree_monomial_sub_monomial_of_lt (K := K) hlt2).symm ▸ le_rfl)
        have hw_lt := weight_lt_of_isFiberSorted hsorted hproj1_eq hproj2_eq hv_ne
        have hw_le := weight_le_of_fiberProdOrder_le hv_le_u hproj1_eq hproj2_eq
        omega
      by_cases hstd1 : projFst u ∈ m₁.standardMonomials (toricIdeal K a₁)
      · have hnot2 : projSnd u ∉ m₂.standardMonomials (toricIdeal K a₂) :=
          fun h2' ↦ hnot_both ⟨hstd1, h2'⟩
        rw [hG₂.mem_standardMonomials_iff] at hnot2
        push Not at hnot2
        obtain ⟨g₂, hg₂G, hg₂0, hg₂_le⟩ := hnot2
        obtain ⟨z₂, hz₂_le, hz₂_proj⟩ := exists_le_projSnd_eq (m₂.degree g₂) u hg₂_le
        have hz₂_sum : z₂.sum (fun _ k ↦ k) ≤ d := by
          rw [← sum_projSnd z₂, hz₂_proj]
          exact (Finset.le_sup (f := fun s : ι₂ →₀ ℕ ↦ s.sum fun _ k ↦ k)
            (m₂.degree_mem_support hg₂0)).trans (hd₂ g₂ hg₂G hg₂0)
        have hz₂_mem : z₂ ∈ boundedExps.filter (fun z ↦ projSnd z = m₂.degree g₂) :=
          Finset.mem_filter.mpr ⟨hmem_boundedExps z₂ hz₂_sum, hz₂_proj⟩
        have hg₂_filt : g₂ ∈ G₂.filter (· ≠ 0) := Finset.mem_filter.mpr ⟨hg₂G, hg₂0⟩
        have hlt₂ := (hex_lift₂ g₂ hg₂_filt z₂ hz₂_mem).choose_spec.2.1
        refine ⟨_, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨⟨g₂, hg₂_filt⟩, Finset.mem_attach _ _,
            Finset.mem_image.mpr ⟨⟨z₂, hz₂_mem⟩, Finset.mem_attach _ _, rfl⟩⟩))),
          monomial_sub_monomial_ne_zero_of_lt (K := K) hlt₂,
          (degree_monomial_sub_monomial_of_lt (K := K) hlt₂).symm ▸ hz₂_le⟩
      · rw [hG₁.mem_standardMonomials_iff] at hstd1
        push Not at hstd1
        obtain ⟨g₁, hg₁G, hg₁0, hg₁_le⟩ := hstd1
        obtain ⟨z₁, hz₁_le, hz₁_proj⟩ := exists_le_projFst_eq _ (m₁.degree g₁) u rfl hg₁_le
        have hz₁_sum : z₁.sum (fun _ k ↦ k) ≤ d := by
          rw [← sum_projFst z₁, hz₁_proj]
          exact (Finset.le_sup (f := fun s : ι₁ →₀ ℕ ↦ s.sum fun _ k ↦ k)
            (m₁.degree_mem_support hg₁0)).trans (hd₁ g₁ hg₁G hg₁0)
        have hz₁_mem : z₁ ∈ boundedExps.filter (fun z ↦ projFst z = m₁.degree g₁) :=
          Finset.mem_filter.mpr ⟨hmem_boundedExps z₁ hz₁_sum, hz₁_proj⟩
        have hg₁_filt : g₁ ∈ G₁.filter (· ≠ 0) := Finset.mem_filter.mpr ⟨hg₁G, hg₁0⟩
        have hlt₁ := (hex_lift₁ g₁ hg₁_filt z₁ hz₁_mem).choose_spec.2.1
        refine ⟨_, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨⟨g₁, hg₁_filt⟩, Finset.mem_attach _ _,
            Finset.mem_image.mpr ⟨⟨z₁, hz₁_mem⟩, Finset.mem_attach _ _, rfl⟩⟩))),
          monomial_sub_monomial_ne_zero_of_lt (K := K) hlt₁,
          (degree_monomial_sub_monomial_of_lt (K := K) hlt₁).symm ▸ hz₁_le⟩
    · -- `u` is not fiber-sorted: divisible by a `2 × 2` fiber quadric
      unfold IsFiberSorted at hsorted
      push Not at hsorted
      obtain ⟨q₁, hq₁, q₂, hq₂, hc, hi, hj⟩ := hsorted
      have hpq_mem : (q₁, q₂) ∈ swapPairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          hc, hi, hj⟩
      let p₁ : σ := ⟨(q₁.val.1, q₂.val.2), hc.trans q₂.property⟩
      let p₂ : σ := ⟨(q₂.val.1, q₁.val.2), hc.symm.trans q₁.property⟩
      have hlt_q : Finsupp.single p₁ 1 + Finsupp.single p₂ 1 ≺[m]
          Finsupp.single q₁ 1 + Finsupp.single q₂ 1 := by
        refine fiberProdOrder_lt_of_weight_lt ?_ ?_ (swap_invWeight_lt hc hi hj)
        · rw [projFst_add, projFst_add]; simp [projFst, p₁, p₂]
        · rw [projSnd_add, projSnd_add]
          simp only [projSnd, Finsupp.mapDomain_single, p₁, p₂]
          exact add_comm _ _
      have hq_ne : q₁ ≠ q₂ := fun h ↦ by subst h; exact Nat.lt_irrefl _ hi
      have hle_u : Finsupp.single q₁ 1 + Finsupp.single q₂ 1 ≤ u := by
        intro r
        have h1_pos : 0 < u q₁ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq₁)
        have h2_pos : 0 < u q₂ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq₂)
        by_cases hr1 : r = q₁
        · subst hr1; simp [Finsupp.single_eq_of_ne hq_ne]; omega
        · by_cases hr2 : r = q₂
          · subst hr2; simp [Finsupp.single_eq_of_ne hq_ne.symm]; omega
          · simp [hr1, hr2]
      refine ⟨quadOfPair (q₁, q₂) hpq_mem, Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨(q₁, q₂), hpq_mem⟩, Finset.mem_attach _ _, rfl⟩)),
        monomial_sub_monomial_ne_zero_of_lt hlt_q,
        (degree_monomial_sub_monomial_of_lt (K := K) hlt_q).symm ▸ hle_u⟩
  · -- Total degree bound `≤ d` for all nonzero members of `G`
    intro g hg _
    rw [Finset.mem_union, Finset.mem_union] at hg
    rcases hg with (hg₁ | hg₂) | hgq
    · simp only [G_lift₁, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
        Subtype.exists] at hg₁
      rcases hg₁ with ⟨g₁, hg₁, z₁, hz₁, rfl⟩
      exact (hex_lift₁ g₁ hg₁ z₁ hz₁).choose_spec.2.2.2
    · simp only [G_lift₂, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
        Subtype.exists] at hg₂
      rcases hg₂ with ⟨g₂, hg₂, z₂, hz₂, rfl⟩
      exact (hex_lift₂ g₂ hg₂ z₂ hz₂).choose_spec.2.2.2
    · simp only [G_quad, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hgq
      rcases hgq with ⟨pq, hpq, rfl⟩
      refine (totalDegree_monomial_sub_monomial_le ?_ ?_).trans hd <;>
      · rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  · -- Homogeneous degree `2` when input Gröbner bases are homogeneous of degree `2`
    intro hhom₁ hhom₂ g hg _
    rw [Finset.mem_union, Finset.mem_union] at hg
    rcases hg with (hg₁ | hg₂) | hgq
    · simp only [G_lift₁, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
        Subtype.exists] at hg₁
      rcases hg₁ with ⟨g₁, hg₁, z₁, hz₁, rfl⟩
      obtain ⟨hg₁G, hg₁0⟩ := Finset.mem_filter.mp hg₁
      obtain ⟨_, hz₁_proj⟩ := Finset.mem_filter.mp hz₁
      have hz₁_sum2 : z₁.sum (fun _ k ↦ k) = 2 := by
        rw [← sum_projFst z₁, hz₁_proj]
        exact ((hhom₁ g₁ hg₁G hg₁0).degree_eq_sum_deg_support (m₁.degree_mem_support hg₁0)).symm
      have hz₂_sum2 : (hex_lift₁ g₁ hg₁ z₁ hz₁).choose.sum (fun _ k ↦ k) = 2 :=
        ((hex_lift₁ g₁ hg₁ z₁ hz₁).choose_spec.2.2.1).trans hz₁_sum2
      exact isHomogeneous_monomial_sub_monomial hz₁_sum2 hz₂_sum2
    · simp only [G_lift₂, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
        Subtype.exists] at hg₂
      rcases hg₂ with ⟨g₂, hg₂, z₂, hz₂, rfl⟩
      obtain ⟨hg₂G, hg₂0⟩ := Finset.mem_filter.mp hg₂
      obtain ⟨_, hz₂_proj⟩ := Finset.mem_filter.mp hz₂
      have hz₂_sum2 : z₂.sum (fun _ k ↦ k) = 2 := by
        rw [← sum_projSnd z₂, hz₂_proj]
        exact ((hhom₂ g₂ hg₂G hg₂0).degree_eq_sum_deg_support (m₂.degree_mem_support hg₂0)).symm
      have hz₁_sum2 : (hex_lift₂ g₂ hg₂ z₂ hz₂).choose.sum (fun _ k ↦ k) = 2 :=
        ((hex_lift₂ g₂ hg₂ z₂ hz₂).choose_spec.2.2.1).trans hz₂_sum2
      exact isHomogeneous_monomial_sub_monomial hz₂_sum2 hz₁_sum2
    · simp only [G_quad, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hgq
      rcases hgq with ⟨pq, hpq, rfl⟩
      refine isHomogeneous_monomial_sub_monomial ?_ ?_ <;>
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]

/-- **Sullivant's Codimension-Zero Toric Fiber Product Gröbner Basis Theorem.**
Given finite height-1 configurations `a₁ : ι₁ → M₁`, `a₂ : ι₂ → M₂` with fiber maps `c₁ : ι₁ → C`,
`c₂ : ι₂ → C` factored through `π₁ : M₁ →+ (C →₀ ℕ)`, `π₂ : M₂ →+ (C →₀ ℕ)`, if `2 ≤ d` and
both factor toric ideals admit Gröbner bases in degree at most `d`, then so does the toric ideal
of their codimension-zero fiber product `TauCeti.fiberProdConfig a₁ a₂ c₁ c₂`. -/
theorem hasBoundedDegreeGroebnerBasis_toricIdeal_fiberProdConfig
    {K ι₁ ι₂ M₁ M₂ C : Type*} [Field K] [AddCommMonoid M₁] [AddCommMonoid M₂]
    [Finite ι₁] [Finite ι₂]
    {a₁ : ι₁ → M₁} {a₂ : ι₂ → M₂} {c₁ : ι₁ → C} {c₂ : ι₂ → C}
    {π₁ : M₁ →+ (C →₀ ℕ)} {π₂ : M₂ →+ (C →₀ ℕ)}
    (hπ₁ : ∀ i, π₁ (a₁ i) = Finsupp.single (c₁ i) 1)
    (hπ₂ : ∀ j, π₂ (a₂ j) = Finsupp.single (c₂ j) 1)
    {d : ℕ} (hd : 2 ≤ d)
    (h1 : HasBoundedDegreeGroebnerBasis K (toricIdeal K a₁) d)
    (h2 : HasBoundedDegreeGroebnerBasis K (toricIdeal K a₂) d) :
    HasBoundedDegreeGroebnerBasis K (toricIdeal K (fiberProdConfig a₁ a₂ c₁ c₂)) d := by
  classical
  have := Fintype.ofFinite ι₁
  have := Fintype.ofFinite ι₂
  obtain ⟨m₁, G₁, hG₁, hd₁⟩ := h1
  obtain ⟨m₂, G₂, hG₂, hd₂⟩ := h2
  obtain ⟨G, hG, hdeg, -⟩ := fiberProdGroebnerCore hπ₁ hπ₂ hd hG₁ hd₁ hG₂ hd₂
  exact ⟨fiberProdOrder m₁ m₂, G, hG, hdeg⟩

/-- **Quadratic Specialization of Sullivant's Toric Fiber Product Theorem.**
If both finite height-1 factor toric ideals admit quadratic Gröbner bases, then so does the toric
ideal of their codimension-zero fiber product. -/
theorem hasQuadraticGroebnerBasis_toricIdeal_fiberProdConfig
    {K ι₁ ι₂ M₁ M₂ C : Type*} [Field K] [AddCommMonoid M₁] [AddCommMonoid M₂]
    [Finite ι₁] [Finite ι₂]
    {a₁ : ι₁ → M₁} {a₂ : ι₂ → M₂} {c₁ : ι₁ → C} {c₂ : ι₂ → C}
    {π₁ : M₁ →+ (C →₀ ℕ)} {π₂ : M₂ →+ (C →₀ ℕ)}
    (hπ₁ : ∀ i, π₁ (a₁ i) = Finsupp.single (c₁ i) 1)
    (hπ₂ : ∀ j, π₂ (a₂ j) = Finsupp.single (c₂ j) 1)
    (h1 : HasQuadraticGroebnerBasis K (toricIdeal K a₁))
    (h2 : HasQuadraticGroebnerBasis K (toricIdeal K a₂)) :
    HasQuadraticGroebnerBasis K (toricIdeal K (fiberProdConfig a₁ a₂ c₁ c₂)) := by
  classical
  have := Fintype.ofFinite ι₁
  have := Fintype.ofFinite ι₂
  obtain ⟨m₁, G₁, hG₁, hhom₁⟩ := h1
  obtain ⟨m₂, G₂, hG₂, hhom₂⟩ := h2
  obtain ⟨G, hG, -, hhom⟩ := fiberProdGroebnerCore hπ₁ hπ₂ le_rfl
    hG₁ (fun g hg hg0 ↦ ((hhom₁ g hg hg0).totalDegree hg0).le)
    hG₂ (fun g hg hg0 ↦ ((hhom₂ g hg hg0).totalDegree hg0).le)
  exact ⟨fiberProdOrder m₁ m₂, G, hG, hhom hhom₁ hhom₂⟩

end FiberProductGroebner

/-! ### 3. Nontrivial witness: `2 × 2` Segre quadric over `ℚ` -/

section Witness

/-- **Witness (`2 × 2` Segre quadric).**
Let `a : Fin 2 → (Fin 2 →₀ ℕ)` be the standard basis `i ↦ single i 1` with trivial fiber label
`c : Fin 2 → Unit`. The toric ideal of the codimension-zero fiber product
`TauCeti.fiberProdConfig a a c c` on `Fin 2 × Fin 2` over `ℚ` admits a quadratic Gröbner basis. -/
theorem hasQuadraticGroebnerBasis_toricIdeal_segreTwoByTwo :
    let a : Fin 2 → (Fin 2 →₀ ℕ) := fun i ↦ Finsupp.single i 1
    let c : Fin 2 → Unit := fun _ ↦ ()
    HasQuadraticGroebnerBasis ℚ (toricIdeal ℚ (fiberProdConfig a a c c)) := by
  intro a c
  let π : (Fin 2 →₀ ℕ) →+ (Unit →₀ ℕ) :=
    { toFun := fun u ↦ Finsupp.single () (u.sum fun _ k ↦ k)
      map_zero' := by simp
      map_add' := fun x y ↦ by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.single_add] }
  have hπ : ∀ i : Fin 2, π (a i) = Finsupp.single (c i) 1 := fun i ↦ by
    change Finsupp.single () ((Finsupp.single i 1).sum fun _ k ↦ k) = Finsupp.single () 1
    simp
  have hfactor : HasQuadraticGroebnerBasis ℚ (toricIdeal ℚ a) := by
    refine ⟨MonomialOrder.lex, ∅, ?_, by simp⟩
    have hbot : toricIdeal ℚ a = ⊥ := by
      rw [eq_bot_iff]
      intro p hp
      have hlin : ∀ u : Fin 2 →₀ ℕ, Finsupp.linearCombination ℕ a u = u := fun u ↦ by
        simp [a, Finsupp.linearCombination_apply, Finsupp.sum_single]
      have h0 := mem_toricIdeal_iff.mp hp
      rw [aeval_single_eq_mapDomainAlgHom] at h0
      have hid : (Finsupp.linearCombination ℕ a).toAddMonoidHom = AddMonoidHom.id _ :=
        AddMonoidHom.ext hlin
      rw [hid, AddMonoidAlgebra.mapDomainAlgHom_id] at h0
      simpa using h0
    rw [hbot, Finset.coe_empty]
    exact (isReducedGroebnerBasis_empty (R := ℚ) MonomialOrder.lex).isGroebnerBasis
  exact hasQuadraticGroebnerBasis_toricIdeal_fiberProdConfig hπ hπ hfactor hfactor

end Witness

end MonomialOrder
