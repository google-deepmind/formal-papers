module

public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import Mathlib.Analysis.Normed.Group.Seminorm
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs
public import TauCeti.Analysis.Normed.Group.ConjInvariant

import PaperLib.GroupTheory.GeometricGroupTheory.DeadEnds

/-!
# Conjugation-Invariant Norms, Conjugacy Word Lengths, and Conjugacy Diameters

This module develops conjugation-invariant group norms (via `GroupSeminorm.IsConjInvariant` from
`TauCeti.Analysis.Normed.Group.ConjInvariant`), normal generation, conjugation word balls,
conjugation word lengths, and boundedness invariants of groups (`namespace Group`) following
Burago--Ivanov--Polterovich (2008) and Kędra--Libman--Martin (2022):
- **Conjugation-invariant group norms and boundedness**: `Group.normDiam`, `Group.IsBoundedGroup`,
  and `Group.isBoundedGroup_of_finite`.
- **Normal generation, conjugate symmetrization, conjugation word balls, and conjugation word
  length**: `Group.NormallyGenerates`, `Group.conjSymm`, `Group.conjBall`, `Group.conjLength`,
  `Group.conjWordNorm`, equational and algebraic APIs (including
  `Group.conjBall_mul_conjBall`, `Group.conjLength_inv`, `Group.conjLength_conj`,
  `Group.conjLength_mul_le`, `Group.isConjInvariant_conjWordNorm`, and
  `Group.conjLength_map_mulEquiv`).
- **Conjugacy diameters, strong boundedness, and uniform boundedness**: `Group.conjDiamSet`,
  `Group.normalGenSetsBounded`, `Group.normalGenSets`, `Group.boundedConjDiameter`,
  `Group.conjugacyDiameter`, `Group.IsStronglyBounded`, `Group.IsUniformlyBounded`,
  isomorphism invariance, subset reduction
  (`Group.boundedConjDiameter_eq_conjugacyDiameter_of_exists_subset`), finiteness criterion
  (`Group.isUniformlyBounded_of_finite`), the equivalence between boundedness and finite conjugacy
  diameter (`Group.isBoundedGroup_iff_conjDiamSet_lt_top`), and concrete `[Nontrivial]` witnesses
  on `Multiplicative (ZMod 2)` and `Multiplicative ℤ`.

## Main declarations

- `Group.normDiam`, `Group.normDiam_def`, `Group.le_normDiam`, `Group.normDiam_le_iff`,
  `Group.normDiam_lt_top_iff_bddAbove`, `Group.IsBoundedGroup`, `Group.isBoundedGroup_def`,
  `Group.isBoundedGroup_iff`, `Group.isBoundedGroup_of_finite`.
- `Group.NormallyGenerates`, `Group.normallyGenerates_def`, `Group.normallyGenerates_iff`,
  `Group.NormallyGenerates.mono`, `Group.NormallyGenerates.map_mulEquiv`.
- `Group.conjSymm`, `Group.conjSymm_def`, `Group.mem_conjSymm_iff`, `Group.conjSymm_inv_eq`,
  `Group.conjSymm_conj_mem`, `Group.submonoid_closure_conjSymm_eq_normalClosure`,
  `Group.conjSymm_mono`, `Group.conjSymm_image_mulEquiv`, `Group.conjSymm_union`,
  `Group.mem_conjSymm_of_mem`, `Group.inv_mem_conjSymm_of_mem`.
- `Group.conjBall`, `Group.conjBall_def`, `Group.mem_conjBall_iff`, `Group.conjBall_zero`,
  `Group.one_mem_conjBall`, `Group.conjBall_mono_nat`, `Group.conjBall_mono_set`,
  `Group.conjBall_one`, `Group.conjSymm_subset_conjBall_one`, `Group.conjBall_mul_conjBall`,
  `Group.conjBall_inv`, `Group.conj_mem_conjBall`.
- `Group.conjLength`, `Group.conjLength_def`, `Group.conjLength_one`,
  `Group.conjLength_eq_zero_iff`, `Group.conjLength_le_iff`,
  `Group.conjLength_eq_one_of_mem_conjSymm`, `Group.conjLength_eq_one_iff`,
  `Group.conjLength_inv`, `Group.conjLength_conj`, `Group.conjLength_mul_le`,
  `Group.conjLength_anti`, `Group.conjWordNorm`, `Group.isConjInvariant_conjWordNorm`,
  `Group.conjLength_map_mulEquiv`.
- `Group.conjDiamSet`, `Group.conjDiamSet_def`, `Group.conjLength_le_conjDiamSet`,
  `Group.conjDiamSet_le_iff`, `Group.conjDiamSet_le_coe_iff`, `Group.le_conjDiamSet_of_exists`,
  `Group.conjDiamSet_anti`, `Group.conjDiamSet_map_mulEquiv`.
- `Group.normalGenSetsBounded`, `Group.normalGenSets`, `Group.boundedConjDiameter`,
  `Group.conjugacyDiameter`, `Group.IsStronglyBounded`, `Group.IsUniformlyBounded`,
  `Group.normalGenSetsBounded_subset_normalGenSets`,
  `Group.boundedConjDiameter_le_conjugacyDiameter`,
  `Group.boundedConjDiameter_eq_conjugacyDiameter_of_exists_subset`,
  `Group.boundedConjDiameter_congr`, `Group.conjugacyDiameter_congr`,
  `Group.isUniformlyBounded_of_finite`, `Group.isBoundedGroup_iff_conjDiamSet_lt_top`.
- `Group.conjugacyDiameter_zmod_two`, `Group.not_isBoundedGroup_multiplicative_int`,
  `Group.conjDiamSet_singleton_one_int`.

## References

* Fawaz Aseeri, Julian Kaspczyk, *The conjugacy diameters of non-abelian finite $p$-groups with
  cyclic maximal subgroups*, arXiv:2401.09645 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace Group

section ConjInvariantNorm

variable {G : Type*} [Group G]

/-- The extended nonnegative diameter $\mathrm{diam}(\nu) = \sup_{g \in G} \nu(g) \in
[0, \infty]$ of a group norm $\nu$ on $G$. -/
noncomputable def normDiam (ν : GroupNorm G) : ENNReal :=
  ⨆ g : G, ENNReal.ofReal (ν g)

/-- Definitional unfolding of `Group.normDiam`. -/
lemma normDiam_def (ν : GroupNorm G) :
    normDiam ν = ⨆ g : G, ENNReal.ofReal (ν g) := by rfl

/-- Every element's norm is bounded above by `Group.normDiam ν`. -/
lemma le_normDiam (ν : GroupNorm G) (g : G) : ENNReal.ofReal (ν g) ≤ normDiam ν :=
  le_iSup (fun x : G ↦ ENNReal.ofReal (ν x)) g

/-- Upper-bound characterization of `Group.normDiam ν`. -/
@[simp, grind =] lemma normDiam_le_iff {ν : GroupNorm G} {c : ENNReal} :
    normDiam ν ≤ c ↔ ∀ g : G, ENNReal.ofReal (ν g) ≤ c :=
  iSup_le_iff

/-- A group norm has finite diameter if and only if its range is bounded above in $\mathbb{R}$. -/
theorem normDiam_lt_top_iff_bddAbove (ν : GroupNorm G) :
    normDiam ν < ⊤ ↔ BddAbove (Set.range (fun g : G ↦ ν g)) := by
  constructor
  · intro hlt
    refine ⟨(normDiam ν).toReal, ?_⟩
    rintro _ ⟨g, rfl⟩
    have hle : ENNReal.ofReal (ν g) ≤ normDiam ν := le_normDiam ν g
    have hne : normDiam ν ≠ ⊤ := hlt.ne
    simpa only [ENNReal.toReal_ofReal (apply_nonneg ν g)] using ENNReal.toReal_mono hne hle
  · rintro ⟨C, hC⟩
    have hle : normDiam ν ≤ ENNReal.ofReal C :=
      normDiam_le_iff.mpr fun g ↦ ENNReal.ofReal_le_ofReal (hC ⟨g, rfl⟩)
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

end ConjInvariantNorm

section BoundedGroup

/-- A group $G$ is bounded (in the sense of Burago--Ivanov--Polterovich) if every
conjugation-invariant group norm on $G$ has finite diameter. -/
@[expose]
def IsBoundedGroup (G : Type*) [Group G] : Prop :=
  ∀ ν : GroupNorm G, ν.toGroupSeminorm.IsConjInvariant → normDiam ν < ⊤

/-- Definitional unfolding of `Group.IsBoundedGroup`. -/
lemma isBoundedGroup_def (G : Type*) [Group G] :
    IsBoundedGroup G =
      (∀ ν : GroupNorm G, ν.toGroupSeminorm.IsConjInvariant → normDiam ν < ⊤) := rfl

/-- Logical characterization of `Group.IsBoundedGroup`. -/
@[simp, grind =] lemma isBoundedGroup_iff {G : Type*} [Group G] :
    IsBoundedGroup G ↔
      ∀ ν : GroupNorm G, ν.toGroupSeminorm.IsConjInvariant → normDiam ν < ⊤ := Iff.rfl

/-- Every finite group is bounded. -/
theorem isBoundedGroup_of_finite {G : Type*} [Group G] [Finite G] : IsBoundedGroup G := fun ν _ ↦
  (normDiam_lt_top_iff_bddAbove ν).mpr (Set.finite_range _).bddAbove

end BoundedGroup

section NormalGenAndConjSymm

variable {G H : Type*} [Group G] [Group H]

/-- A subset $S \subseteq G$ normally generates $G$ if its normal closure is all of $G$. -/
@[expose]
def NormallyGenerates (S : Set G) : Prop :=
  Subgroup.normalClosure S = ⊤

/-- Definitional unfolding of `Group.NormallyGenerates`. -/
lemma normallyGenerates_def (S : Set G) :
    NormallyGenerates S = (Subgroup.normalClosure S = ⊤) := rfl

/-- Logical characterization of `Group.NormallyGenerates`. -/
@[simp, grind =] lemma normallyGenerates_iff {S : Set G} :
    NormallyGenerates S ↔ Subgroup.normalClosure S = ⊤ := Iff.rfl

/-- Monotonicity of normal generation under set inclusion. -/
lemma NormallyGenerates.mono {S T : Set G} (hS : NormallyGenerates S) (hST : S ⊆ T) :
    NormallyGenerates T :=
  eq_top_iff.mpr (hS ▸ Subgroup.normalClosure_mono hST)

/-- Normal generation is preserved under multiplicative group isomorphisms. -/
theorem NormallyGenerates.map_mulEquiv {S : Set G} (hS : NormallyGenerates S) (e : G ≃* H) :
    NormallyGenerates (e '' S) := by
  have himg : (e : G → H) '' S = (e.toMonoidHom : G → H) '' S := rfl
  rw [normallyGenerates_iff, himg, ← Subgroup.map_normalClosure S e.toMonoidHom e.surjective, hS]
  exact Subgroup.map_top_of_surjective e.toMonoidHom e.surjective

/-- The conjugate symmetrization $\mathrm{Conj}_G(S^{\pm 1}) =
\{ h^{-1} s h \mid h \in G,\ s \in S \text{ or } s^{-1} \in S \}$ of a subset $S \subseteq G$. -/
def conjSymm (S : Set G) : Set G :=
  {x : G | ∃ h : G, ∃ s : G, (s ∈ S ∨ s⁻¹ ∈ S) ∧ x = h⁻¹ * s * h}

/-- Definitional unfolding of `Group.conjSymm`. -/
lemma conjSymm_def (S : Set G) :
    conjSymm S = {x : G | ∃ h : G, ∃ s : G, (s ∈ S ∨ s⁻¹ ∈ S) ∧ x = h⁻¹ * s * h} := by rfl

/-- Membership criterion for `Group.conjSymm S`. -/
@[simp, grind =] lemma mem_conjSymm_iff {S : Set G} {x : G} :
    x ∈ conjSymm S ↔ ∃ h : G, ∃ s : G, (s ∈ S ∨ s⁻¹ ∈ S) ∧ x = h⁻¹ * s * h := Iff.rfl

/-- Every element of $S$ lies in `Group.conjSymm S`. -/
lemma mem_conjSymm_of_mem {S : Set G} {s : G} (hs : s ∈ S) : s ∈ conjSymm S :=
  ⟨1, s, Or.inl hs, by simp⟩

/-- The inverse of every element of $S$ lies in `Group.conjSymm S`. -/
lemma inv_mem_conjSymm_of_mem {S : Set G} {s : G} (hs : s ∈ S) : s⁻¹ ∈ conjSymm S :=
  ⟨1, s⁻¹, Or.inr (by simpa using hs), by simp⟩

/-- `Group.conjSymm S` is closed under inversion. -/
lemma conjSymm_inv_mem {S : Set G} {x : G} (hx : x ∈ conjSymm S) : x⁻¹ ∈ conjSymm S := by
  rcases hx with ⟨h, s, hs, rfl⟩
  refine ⟨h, s⁻¹, hs.elim (fun h1 ↦ Or.inr (by simpa using h1)) Or.inl, ?_⟩
  simp [mul_assoc]

/-- Pointwise inversion fixes `Group.conjSymm S`. -/
@[simp, grind =] lemma conjSymm_inv_eq (S : Set G) : (conjSymm S)⁻¹ = conjSymm S := by
  ext x
  exact ⟨fun hx ↦ by simpa using conjSymm_inv_mem (Set.mem_inv.mp hx),
    fun hx ↦ Set.mem_inv.mpr (conjSymm_inv_mem hx)⟩

/-- `Group.conjSymm S` is invariant under conjugation. -/
lemma conjSymm_conj_mem {S : Set G} {x : G} (hx : x ∈ conjSymm S) (g : G) :
    g⁻¹ * x * g ∈ conjSymm S := by
  rcases hx with ⟨h, s, hs, rfl⟩
  refine ⟨h * g, s, hs, ?_⟩
  simp [mul_assoc]

/-- Monotonicity of `Group.conjSymm` in the subset. -/
lemma conjSymm_mono {S T : Set G} (hST : S ⊆ T) : conjSymm S ⊆ conjSymm T := by
  rintro x ⟨h, s, hs, rfl⟩
  exact ⟨h, s, hs.imp (fun h1 ↦ hST h1) (fun h2 ↦ hST h2), rfl⟩

/-- `Group.conjSymm` distributes over unions. -/
lemma conjSymm_union (S T : Set G) : conjSymm (S ∪ T) = conjSymm S ∪ conjSymm T := by
  ext x
  simp only [mem_conjSymm_iff, Set.mem_union]
  constructor
  · rintro ⟨h, s, (hS | hT) | (hSi | hTi), rfl⟩
    · exact Or.inl ⟨h, s, Or.inl hS, rfl⟩
    · exact Or.inr ⟨h, s, Or.inl hT, rfl⟩
    · exact Or.inl ⟨h, s, Or.inr hSi, rfl⟩
    · exact Or.inr ⟨h, s, Or.inr hTi, rfl⟩
  · rintro (⟨h, s, hs, rfl⟩ | ⟨h, s, hs, rfl⟩)
    · exact ⟨h, s, hs.imp Or.inl Or.inl, rfl⟩
    · exact ⟨h, s, hs.imp Or.inr Or.inr, rfl⟩

/-- `Group.conjSymm` commutes with multiplicative group isomorphisms. -/
lemma conjSymm_image_mulEquiv (e : G ≃* H) (S : Set G) :
    conjSymm (e '' S) = e '' conjSymm S := by
  ext y
  constructor
  · rintro ⟨h, t, ht, rfl⟩
    refine ⟨e.symm h⁻¹ * e.symm t * e.symm h, ?_, by simp⟩
    refine ⟨e.symm h, e.symm t, ?_, by rw [map_inv]⟩
    rcases ht with ⟨s, hs, hst⟩ | ⟨s, hs, hst⟩
    · exact Or.inl (by rw [← hst, e.symm_apply_apply]; exact hs)
    · refine Or.inr ?_
      have : (e.symm t)⁻¹ = s := by
        apply e.injective
        rw [map_inv, e.apply_symm_apply, ← hst]
      rwa [this]
  · rintro ⟨x, ⟨h, s, hs, rfl⟩, rfl⟩
    refine ⟨e h, e s, ?_, by simp⟩
    rcases hs with hS | hSi
    · exact Or.inl ⟨s, hS, rfl⟩
    · exact Or.inr ⟨s⁻¹, hSi, map_inv e s⟩

/-- The submonoid generated by `Group.conjSymm S` equals the underlying submonoid of
`Subgroup.normalClosure S`. -/
theorem submonoid_closure_conjSymm_eq_normalClosure (S : Set G) :
    Submonoid.closure (conjSymm S) = (Subgroup.normalClosure S).toSubmonoid := by
  apply le_antisymm
  · rw [Submonoid.closure_le]
    rintro x ⟨h, s, hs, rfl⟩
    have hs_mem : s ∈ Subgroup.normalClosure S := by
      rcases hs with hS | hSi
      · exact Subgroup.subset_normalClosure hS
      · exact inv_inv s ▸ Subgroup.inv_mem _ (Subgroup.subset_normalClosure hSi)
    have hconj : h⁻¹ * s * (h⁻¹)⁻¹ ∈ Subgroup.normalClosure S :=
      (Subgroup.normalClosure_normal (s := S)).conj_mem s hs_mem h⁻¹
    rw [inv_inv] at hconj
    exact hconj
  · let N : Subgroup G :=
      { Submonoid.closure (conjSymm S) with
        inv_mem' := fun {x} hx ↦ by
          induction hx using Submonoid.closure_induction with
          | mem y hy => exact Submonoid.subset_closure (conjSymm_inv_mem hy)
          | one => rw [inv_one]; exact Submonoid.one_mem _
          | mul _ _ _ _ ih₁ ih₂ => rw [mul_inv_rev]; exact Submonoid.mul_mem _ ih₂ ih₁ }
    have hN_normal : N.Normal := ⟨fun n hn g ↦ by
      change n ∈ Submonoid.closure (conjSymm S) at hn
      change g * n * g⁻¹ ∈ Submonoid.closure (conjSymm S)
      induction hn using Submonoid.closure_induction with
      | mem y hy =>
        have h := conjSymm_conj_mem hy g⁻¹
        rw [inv_inv] at h
        exact Submonoid.subset_closure h
      | one => rw [mul_one, mul_inv_cancel]; exact Submonoid.one_mem _
      | mul a b _ _ iha ihb =>
        have hmul : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by
          simp [mul_assoc]
        rw [hmul]
        exact Submonoid.mul_mem _ iha ihb⟩
    exact Subgroup.normalClosure_le_normal (N := N) fun s hs ↦
      Submonoid.subset_closure (mem_conjSymm_of_mem hs)

end NormalGenAndConjSymm

section ConjBallAndLength

variable {G H : Type*} [Group G] [Group H]

/-- The conjugation word ball $B_X(n)$ of radius $n \in \mathbb{N}$ around $1 \in G$ with respect
to $X \subseteq G$, consisting of products of at most $n$ elements of `Group.conjSymm X`. -/
def conjBall (X : Set G) (n : ℕ) : Set G :=
  {g : G | ∃ w : List G, Monoid.IsWordOver (conjSymm X) w g ∧ w.length ≤ n}

/-- Definitional unfolding of `Group.conjBall`. -/
lemma conjBall_def (X : Set G) (n : ℕ) :
    conjBall X n = {g : G | ∃ w : List G, Monoid.IsWordOver (conjSymm X) w g ∧ w.length ≤ n} := by
  rfl

/-- Membership criterion for `Group.conjBall X n`. -/
@[simp, grind =] lemma mem_conjBall_iff {X : Set G} {n : ℕ} {g : G} :
    g ∈ conjBall X n ↔ ∃ w : List G, Monoid.IsWordOver (conjSymm X) w g ∧ w.length ≤ n := Iff.rfl

/-- The conjugation word ball of radius $0$ is the singleton $\{1\}$. -/
@[simp, grind =] lemma conjBall_zero (X : Set G) : conjBall X 0 = {1} := by
  ext g
  simp only [mem_conjBall_iff, Set.mem_singleton_iff, Nat.le_zero]
  constructor
  · rintro ⟨w, hw, hlen⟩
    rw [List.eq_nil_of_length_eq_zero hlen] at hw
    exact hw.2.symm
  · rintro rfl
    exact ⟨[], Monoid.IsWordOver.nil _, rfl⟩

/-- The identity element lies in every conjugation word ball. -/
lemma one_mem_conjBall (X : Set G) (n : ℕ) : (1 : G) ∈ conjBall X n :=
  ⟨[], Monoid.IsWordOver.nil _, Nat.zero_le n⟩

/-- Monotonicity of `Group.conjBall` in the radius. -/
lemma conjBall_mono_nat {X : Set G} {m n : ℕ} (h : m ≤ n) : conjBall X m ⊆ conjBall X n :=
  fun _ ⟨w, hw, hlen⟩ ↦ ⟨w, hw, hlen.trans h⟩

/-- Monotonicity of `Group.conjBall` in the generating subset. -/
lemma conjBall_mono_set {X Y : Set G} (h : X ⊆ Y) (n : ℕ) : conjBall X n ⊆ conjBall Y n :=
  fun _ ⟨w, hw, hlen⟩ ↦ ⟨w, hw.mono (conjSymm_mono h), hlen⟩

/-- The conjugation word ball of radius $1$ is $\{1\} \cup \mathrm{Conj}_G(X^{\pm 1})$. -/
lemma conjBall_one (X : Set G) : conjBall X 1 = insert 1 (conjSymm X) := by
  ext g
  simp only [mem_conjBall_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨w, hw, hlen⟩
    cases w with
    | nil => exact Or.inl hw.2.symm
    | cons a l =>
      have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hl0
      have ha : a = g := by simpa using hw.2
      exact Or.inr (ha ▸ hw.1 a List.mem_cons_self)
  · rintro (rfl | hg)
    · exact ⟨[], Monoid.IsWordOver.nil _, Nat.zero_le 1⟩
    · exact ⟨[g], Monoid.IsWordOver.singleton hg, le_rfl⟩

/-- `Group.conjSymm X` is contained in `Group.conjBall X 1`. -/
lemma conjSymm_subset_conjBall_one (X : Set G) : conjSymm X ⊆ conjBall X 1 := by
  rw [conjBall_one]
  exact Set.subset_insert _ _

/-- Pointwise multiplication of conjugation word balls is additive in the radii:
$B_X(n) \cdot B_X(m) = B_X(n + m)$. -/
theorem conjBall_mul_conjBall (X : Set G) (n m : ℕ) :
    conjBall X n * conjBall X m = conjBall X (n + m) := by
  ext g
  constructor
  · rintro ⟨x, ⟨w₁, hw₁, hlen₁⟩, y, ⟨w₂, hw₂, hlen₂⟩, rfl⟩
    exact ⟨w₁ ++ w₂, hw₁.append hw₂, by rw [List.length_append]; omega⟩
  · rintro ⟨w, hw, hlen⟩
    have htake : Monoid.IsWordOver (conjSymm X) (w.take n) (w.take n).prod :=
      ⟨fun a ha ↦ hw.1 a (List.mem_of_mem_take ha), rfl⟩
    have hdrop : Monoid.IsWordOver (conjSymm X) (w.drop n) (w.drop n).prod :=
      ⟨fun a ha ↦ hw.1 a (List.mem_of_mem_drop ha), rfl⟩
    refine ⟨(w.take n).prod, ⟨w.take n, htake, List.length_take_le n w⟩,
      (w.drop n).prod, ⟨w.drop n, hdrop, ?_⟩, ?_⟩
    · rw [List.length_drop]; omega
    · dsimp only
      rw [← List.prod_append, List.take_append_drop, hw.2]

/-- Conjugation word balls are invariant under pointwise inversion. -/
@[simp, grind =] lemma conjBall_inv (X : Set G) (n : ℕ) : (conjBall X n)⁻¹ = conjBall X n := by
  have hsub : ∀ g ∈ conjBall X n, g⁻¹ ∈ conjBall X n := by
    rintro g ⟨w, hw, hlen⟩
    refine ⟨w.reverse.map Inv.inv, ⟨fun a ha ↦ ?_, ?_⟩, by simpa using hlen⟩
    · rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
      exact conjSymm_inv_mem (hw.1 b (List.mem_reverse.mp hb))
    · rw [List.map_reverse, ← List.prod_inv_reverse, hw.2]
  ext g
  exact ⟨fun hg ↦ by simpa using hsub g⁻¹ (Set.mem_inv.mp hg),
    fun hg ↦ Set.mem_inv.mpr (hsub g hg)⟩

/-- Conjugation word balls are invariant under conjugation. -/
lemma conj_mem_conjBall {X : Set G} {n : ℕ} {g h : G} (hg : g ∈ conjBall X n) :
    h⁻¹ * g * h ∈ conjBall X n := by
  rcases hg with ⟨w, hw, hlen⟩
  have hprod : ∀ u : List G, (u.map fun a ↦ h⁻¹ * a * h).prod = h⁻¹ * u.prod * h := fun u ↦ by
    induction u with
    | nil => simp
    | cons a u ih =>
      rw [List.map_cons, List.prod_cons, ih, List.prod_cons]
      simp [mul_assoc]
  refine ⟨w.map fun a ↦ h⁻¹ * a * h, ⟨fun x hx ↦ ?_, by rw [hprod, hw.2]⟩,
    by simpa using hlen⟩
  rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
  exact conjSymm_conj_mem (hw.1 a ha) h

/-- The conjugation word length $\|g\|_S$ of $g \in G$ with respect to $S \subseteq G$, defined as
the monoid subset word length over `Group.conjSymm S` (defaulting to $0$ outside
`Subgroup.normalClosure S`). -/
noncomputable def conjLength (S : Set G) (g : G) : ℕ :=
  Monoid.setWordLength (conjSymm S) g

/-- Definitional unfolding of `Group.conjLength`. -/
lemma conjLength_def (S : Set G) (g : G) :
    conjLength S g = Monoid.setWordLength (conjSymm S) g := by rfl

/-- The identity element has conjugation word length $0$. -/
@[simp, grind =] lemma conjLength_one (S : Set G) : conjLength S (1 : G) = 0 :=
  Monoid.setWordLength_one (conjSymm S)

private lemma mem_closure_conjSymm_of_normallyGenerates {S : Set G} (hS : NormallyGenerates S)
    (g : G) : g ∈ Submonoid.closure (conjSymm S) := by
  rw [submonoid_closure_conjSymm_eq_normalClosure, hS]
  trivial

/-- When $S$ normally generates $G$, `Group.conjLength S g = 0` holds if and only if $g = 1$. -/
theorem conjLength_eq_zero_iff {S : Set G} (hS : NormallyGenerates S) (g : G) :
    conjLength S g = 0 ↔ g = 1 :=
  Monoid.setWordLength_eq_zero_iff_of_mem_closure (mem_closure_conjSymm_of_normallyGenerates hS g)

/-- When $S$ normally generates $G$, `Group.conjLength S g ≤ n` holds if and only if
$g \in B_S(n)$. -/
theorem conjLength_le_iff {S : Set G} (hS : NormallyGenerates S) (g : G) (n : ℕ) :
    conjLength S g ≤ n ↔ g ∈ conjBall S n := by
  constructor
  · intro hle
    obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength
      (mem_closure_conjSymm_of_normallyGenerates hS g)
    exact ⟨w, hw, hlen.le.trans hle⟩
  · rintro ⟨w, hw, hlen⟩
    exact (Monoid.setWordLength_le_length hw).trans hlen

/-- Every non-identity element of `Group.conjSymm S` has conjugation word length $1$. -/
lemma conjLength_eq_one_of_mem_conjSymm {S : Set G} {g : G} (hg : g ∈ conjSymm S) (hg1 : g ≠ 1) :
    conjLength S g = 1 := by
  apply le_antisymm (Monoid.setWordLength_le_one_of_mem hg)
  by_contra! hlt
  have h0 : conjLength S g = 0 := Nat.lt_one_iff.mp hlt
  exact hg1 ((Monoid.setWordLength_eq_zero_iff_of_mem_closure
    (Submonoid.subset_closure hg)).mp h0)

/-- When $S$ normally generates $G$, `Group.conjLength S g = 1` holds if and only if
$g \in \mathrm{Conj}_G(S^{\pm 1})$ and $g \ne 1$. -/
theorem conjLength_eq_one_iff {S : Set G} (hS : NormallyGenerates S) (g : G) :
    conjLength S g = 1 ↔ g ∈ conjSymm S ∧ g ≠ 1 := by
  refine ⟨fun h1 ↦ ?_, fun ⟨hg, hg1⟩ ↦ conjLength_eq_one_of_mem_conjSymm hg hg1⟩
  have hg1 : g ≠ 1 := fun h ↦ by simp [h] at h1
  have hball : g ∈ conjBall S 1 := (conjLength_le_iff hS g 1).mp h1.le
  rw [conjBall_one] at hball
  exact ⟨hball.resolve_left hg1, hg1⟩

private lemma conjLength_inv_le (S : Set G) (g : G) : conjLength S g⁻¹ ≤ conjLength S g := by
  by_cases hg : g ∈ Submonoid.closure (conjSymm S)
  · obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hg
    have hw_inv : Monoid.IsWordOver (conjSymm S) (w.reverse.map Inv.inv) g⁻¹ := by
      refine ⟨fun x hx ↦ ?_, by rw [List.map_reverse, ← List.prod_inv_reverse, hw.2]⟩
      rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      exact conjSymm_inv_mem (hw.1 a (List.mem_reverse.mp ha))
    exact (Monoid.setWordLength_le_length hw_inv).trans_eq (by simp [hlen, conjLength_def])
  · have hginv : g⁻¹ ∉ Submonoid.closure (conjSymm S) := by
      rw [submonoid_closure_conjSymm_eq_normalClosure] at hg ⊢
      exact fun h ↦ hg (by simpa using Subgroup.inv_mem _ h)
    rw [conjLength_def, Monoid.setWordLength_eq_zero_of_notMem_closure hginv]
    exact Nat.zero_le _

/-- Conjugation word length is invariant under inversion. -/
@[simp, grind =] theorem conjLength_inv (S : Set G) (g : G) :
    conjLength S g⁻¹ = conjLength S g :=
  le_antisymm (conjLength_inv_le S g) (by simpa only [inv_inv] using conjLength_inv_le S g⁻¹)

private lemma conjLength_conj_le (S : Set G) (g h : G) :
    conjLength S (h⁻¹ * g * h) ≤ conjLength S g := by
  by_cases hg : g ∈ Submonoid.closure (conjSymm S)
  · obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hg
    have hprod : ∀ u : List G, (u.map fun a ↦ h⁻¹ * a * h).prod = h⁻¹ * u.prod * h := fun u ↦ by
      induction u with
      | nil => simp
      | cons a u ih =>
        rw [List.map_cons, List.prod_cons, ih, List.prod_cons]
        simp [mul_assoc]
    have hw_conj : Monoid.IsWordOver (conjSymm S) (w.map fun a ↦ h⁻¹ * a * h) (h⁻¹ * g * h) := by
      refine ⟨fun x hx ↦ ?_, by rw [hprod, hw.2]⟩
      rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      exact conjSymm_conj_mem (hw.1 a ha) h
    exact (Monoid.setWordLength_le_length hw_conj).trans_eq (by simp [hlen, conjLength_def])
  · have hgc : h⁻¹ * g * h ∉ Submonoid.closure (conjSymm S) := by
      rw [submonoid_closure_conjSymm_eq_normalClosure] at hg ⊢
      intro hc
      have hback := (Subgroup.normalClosure_normal (s := S)).conj_mem (h⁻¹ * g * h) hc h
      apply hg
      simpa [mul_assoc] using hback
    rw [conjLength_def, Monoid.setWordLength_eq_zero_of_notMem_closure hgc]
    exact Nat.zero_le _

/-- Conjugation word length is invariant under conjugation. -/
@[simp, grind =] theorem conjLength_conj (S : Set G) (g h : G) :
    conjLength S (h⁻¹ * g * h) = conjLength S g := by
  refine le_antisymm (conjLength_conj_le S g h) ?_
  have hback := conjLength_conj_le S (h⁻¹ * g * h) h⁻¹
  simpa [mul_assoc] using hback

/-- Subadditivity of `Group.conjLength` when $S$ normally generates $G$. -/
theorem conjLength_mul_le {S : Set G} (hS : NormallyGenerates S) (g h : G) :
    conjLength S (g * h) ≤ conjLength S g + conjLength S h :=
  Monoid.setWordLength_mul_le
    (mem_closure_conjSymm_of_normallyGenerates hS g)
    (mem_closure_conjSymm_of_normallyGenerates hS h)

/-- Antitonicity of `Group.conjLength` in the normally generating subset. -/
theorem conjLength_anti {S T : Set G} (hST : S ⊆ T) (hS : NormallyGenerates S) (g : G) :
    conjLength T g ≤ conjLength S g :=
  (conjLength_le_iff (hS.mono hST) g (conjLength S g)).mpr
    (conjBall_mono_set hST _ ((conjLength_le_iff hS g (conjLength S g)).mp le_rfl))

/-- The real-valued conjugation word norm associated to a normally generating subset
$S \subseteq G$. -/
noncomputable def conjWordNorm (S : Set G) (hS : NormallyGenerates S) : GroupNorm G where
  toFun g := (conjLength S g : ℝ)
  map_one' := by simp
  mul_le' x y := by exact_mod_cast conjLength_mul_le hS x y
  inv' x := by simp
  eq_one_of_map_eq_zero' x hx := by
    exact (conjLength_eq_zero_iff hS x).mp (Nat.cast_eq_zero.mp hx)

/-- Evaluation of `Group.conjWordNorm`. -/
@[simp, grind =] lemma conjWordNorm_apply (S : Set G) (hS : NormallyGenerates S) (g : G) :
    conjWordNorm S hS g = (conjLength S g : ℝ) := by rfl

/-- Every conjugation word norm is conjugation-invariant. -/
theorem isConjInvariant_conjWordNorm (S : Set G) (hS : NormallyGenerates S) :
    (conjWordNorm S hS).toGroupSeminorm.IsConjInvariant :=
  (GroupSeminorm.isConjInvariant_iff _).mpr fun g h ↦ by
    change conjWordNorm S hS (h * g * h⁻¹) = conjWordNorm S hS g
    have hconj : h * g * h⁻¹ = (h⁻¹)⁻¹ * g * h⁻¹ := by rw [inv_inv]
    rw [hconj, conjWordNorm_apply, conjWordNorm_apply, conjLength_conj]

/-- Conjugation word length is preserved under multiplicative group isomorphisms. -/
theorem conjLength_map_mulEquiv (e : G ≃* H) (S : Set G) (g : G) :
    conjLength (e '' S) (e g) = conjLength S g := by
  rw [conjLength_def, conjLength_def, Monoid.setWordLength_def, Monoid.setWordLength_def]
  congr 1
  ext n
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w.map e.symm, ⟨fun a ha ↦ ?_, ?_⟩, List.length_map _⟩
    · rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
      have hb' := hw.1 b hb
      rw [conjSymm_image_mulEquiv] at hb'
      rcases hb' with ⟨x, hx, rfl⟩
      simpa using hx
    · rw [← map_list_prod e.symm, hw.2, e.symm_apply_apply]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w.map e, ⟨fun b hb ↦ ?_, ?_⟩, List.length_map _⟩
    · rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
      rw [conjSymm_image_mulEquiv]
      exact ⟨a, hw.1 a ha, rfl⟩
    · rw [← map_list_prod e, hw.2]

end ConjBallAndLength

section ConjDiamSet

variable {G H : Type*} [Group G] [Group H]

/-- The conjugacy diameter $\mathrm{diam}_S(G) = \sup_{g \in G} \|g\|_S \in \mathbb{N} \cup
\{\infty\}$ of a group $G$ with respect to $S \subseteq G$. -/
noncomputable def conjDiamSet (S : Set G) : ENat :=
  ⨆ g : G, (conjLength S g : ENat)

/-- Definitional unfolding of `Group.conjDiamSet`. -/
lemma conjDiamSet_def (S : Set G) :
    conjDiamSet S = ⨆ g : G, (conjLength S g : ENat) := by rfl

/-- Every element's conjugation word length is bounded above by `Group.conjDiamSet S`. -/
lemma conjLength_le_conjDiamSet (S : Set G) (g : G) : (conjLength S g : ENat) ≤ conjDiamSet S :=
  le_iSup (fun x : G ↦ (conjLength S x : ENat)) g

/-- Upper-bound characterization of `Group.conjDiamSet S`. -/
@[simp, grind =] lemma conjDiamSet_le_iff {S : Set G} {d : ENat} :
    conjDiamSet S ≤ d ↔ ∀ g : G, (conjLength S g : ENat) ≤ d := iSup_le_iff

/-- When $S$ normally generates $G$, `Group.conjDiamSet S ≤ k` holds if and only if
$G \subseteq B_S(k)$. -/
theorem conjDiamSet_le_coe_iff {S : Set G} (hS : NormallyGenerates S) (k : ℕ) :
    conjDiamSet S ≤ k ↔ ∀ g : G, g ∈ conjBall S k := by
  rw [conjDiamSet_le_iff]
  exact forall_congr' fun g ↦ by rw [Nat.cast_le, conjLength_le_iff hS g k]

/-- Lower bound on `Group.conjDiamSet S` witnessed by a single element. -/
lemma le_conjDiamSet_of_exists {S : Set G} {d : ENat}
    (h : ∃ g : G, d ≤ (conjLength S g : ENat)) : d ≤ conjDiamSet S :=
  let ⟨g, hg⟩ := h; hg.trans (conjLength_le_conjDiamSet S g)

/-- Antitonicity of `Group.conjDiamSet` in the normally generating subset. -/
theorem conjDiamSet_anti {S T : Set G} (hST : S ⊆ T) (hS : NormallyGenerates S) :
    conjDiamSet T ≤ conjDiamSet S :=
  conjDiamSet_le_iff.mpr fun g ↦
    (Nat.cast_le.mpr (conjLength_anti hST hS g)).trans (conjLength_le_conjDiamSet S g)

/-- `Group.conjDiamSet` is preserved under multiplicative group isomorphisms. -/
theorem conjDiamSet_map_mulEquiv (e : G ≃* H) (S : Set G) :
    conjDiamSet (e '' S) = conjDiamSet S := by
  apply le_antisymm
  · refine conjDiamSet_le_iff.mpr fun y ↦ ?_
    rw [← e.apply_symm_apply y, conjLength_map_mulEquiv]
    exact conjLength_le_conjDiamSet S (e.symm y)
  · refine conjDiamSet_le_iff.mpr fun x ↦ ?_
    rw [← conjLength_map_mulEquiv e S x]
    exact conjLength_le_conjDiamSet (e '' S) (e x)

end ConjDiamSet

section ConjugacyDiameters

/-- The family $\Gamma_n(G)$ of finite normally generating subsets of $G$ of cardinality at most
$n$. -/
def normalGenSetsBounded (G : Type*) [Group G] (n : ℕ) : Set (Set G) :=
  {S : Set G | S.Finite ∧ S.ncard ≤ n ∧ NormallyGenerates S}

/-- Definitional unfolding of `Group.normalGenSetsBounded`. -/
lemma normalGenSetsBounded_def (G : Type*) [Group G] (n : ℕ) :
    normalGenSetsBounded G n =
      {S : Set G | S.Finite ∧ S.ncard ≤ n ∧ NormallyGenerates S} := by rfl

/-- Membership criterion for `Group.normalGenSetsBounded G n`. -/
@[simp, grind =] lemma mem_normalGenSetsBounded_iff {G : Type*} [Group G] {n : ℕ} {S : Set G} :
    S ∈ normalGenSetsBounded G n ↔ S.Finite ∧ S.ncard ≤ n ∧ NormallyGenerates S := Iff.rfl

/-- The family $\Gamma(G)$ of all finite normally generating subsets of $G$. -/
def normalGenSets (G : Type*) [Group G] : Set (Set G) :=
  {S : Set G | S.Finite ∧ NormallyGenerates S}

/-- Definitional unfolding of `Group.normalGenSets`. -/
lemma normalGenSets_def (G : Type*) [Group G] :
    normalGenSets G = {S : Set G | S.Finite ∧ NormallyGenerates S} := by rfl

/-- Membership criterion for `Group.normalGenSets G`. -/
@[simp, grind =] lemma mem_normalGenSets_iff {G : Type*} [Group G] {S : Set G} :
    S ∈ normalGenSets G ↔ S.Finite ∧ NormallyGenerates S := Iff.rfl

/-- Every bounded-size finite normally generating set belongs to `Group.normalGenSets G`. -/
lemma normalGenSetsBounded_subset_normalGenSets (G : Type*) [Group G] (n : ℕ) :
    normalGenSetsBounded G n ⊆ normalGenSets G := fun _ ⟨hfin, _, hgen⟩ ↦ ⟨hfin, hgen⟩

/-- The $n$-bounded conjugacy diameter $\Delta_n(G) = \sup_{S \in \Gamma_n(G)} \mathrm{diam}_S(G)
\in \mathbb{N} \cup \{\infty\}$. -/
noncomputable def boundedConjDiameter (G : Type*) [Group G] (n : ℕ) : ENat :=
  ⨆ S ∈ normalGenSetsBounded G n, conjDiamSet S

/-- Definitional unfolding of `Group.boundedConjDiameter`. -/
lemma boundedConjDiameter_def (G : Type*) [Group G] (n : ℕ) :
    boundedConjDiameter G n = ⨆ S ∈ normalGenSetsBounded G n, conjDiamSet S := by rfl

/-- The conjugacy diameter $\Delta(G) = \sup_{S \in \Gamma(G)} \mathrm{diam}_S(G) \in
\mathbb{N} \cup \{\infty\}$. -/
noncomputable def conjugacyDiameter (G : Type*) [Group G] : ENat :=
  ⨆ S ∈ normalGenSets G, conjDiamSet S

/-- Definitional unfolding of `Group.conjugacyDiameter`. -/
lemma conjugacyDiameter_def (G : Type*) [Group G] :
    conjugacyDiameter G = ⨆ S ∈ normalGenSets G, conjDiamSet S := by rfl

/-- A group $G$ is strongly bounded if $\Delta_n(G) < \infty$ for every $n \in \mathbb{N}$. -/
@[expose]
def IsStronglyBounded (G : Type*) [Group G] : Prop := ∀ n : ℕ, boundedConjDiameter G n < ⊤

/-- Definitional unfolding of `Group.IsStronglyBounded`. -/
lemma isStronglyBounded_def (G : Type*) [Group G] :
    IsStronglyBounded G = (∀ n : ℕ, boundedConjDiameter G n < ⊤) := rfl

/-- Logical characterization of `Group.IsStronglyBounded`. -/
@[simp, grind =] lemma isStronglyBounded_iff {G : Type*} [Group G] :
    IsStronglyBounded G ↔ ∀ n : ℕ, boundedConjDiameter G n < ⊤ := Iff.rfl

/-- A group $G$ is uniformly bounded if $\Delta(G) < \infty$. -/
@[expose]
def IsUniformlyBounded (G : Type*) [Group G] : Prop := conjugacyDiameter G < ⊤

/-- Definitional unfolding of `Group.IsUniformlyBounded`. -/
lemma isUniformlyBounded_def (G : Type*) [Group G] :
    IsUniformlyBounded G = (conjugacyDiameter G < ⊤) := rfl

/-- Logical characterization of `Group.IsUniformlyBounded`. -/
@[simp, grind =] lemma isUniformlyBounded_iff {G : Type*} [Group G] :
    IsUniformlyBounded G ↔ conjugacyDiameter G < ⊤ := Iff.rfl

/-- For every $n \in \mathbb{N}$, $\Delta_n(G) \le \Delta(G)$. -/
theorem boundedConjDiameter_le_conjugacyDiameter (G : Type*) [Group G] (n : ℕ) :
    boundedConjDiameter G n ≤ conjugacyDiameter G :=
  biSup_mono (normalGenSetsBounded_subset_normalGenSets G n)

/-- Every uniformly bounded group is strongly bounded. -/
theorem IsUniformlyBounded.isStronglyBounded {G : Type*} [Group G]
    (h : IsUniformlyBounded G) : IsStronglyBounded G := fun n ↦
  lt_of_le_of_lt (boundedConjDiameter_le_conjugacyDiameter G n) h

/-- If every finite normally generating subset of $G$ contains a normally generating subset of
cardinality at most $n$, then $\Delta_n(G) = \Delta(G)$. -/
theorem boundedConjDiameter_eq_conjugacyDiameter_of_exists_subset (G : Type*) [Group G] (n : ℕ)
    (h : ∀ S ∈ normalGenSets G, ∃ T ⊆ S, T ∈ normalGenSetsBounded G n) :
    boundedConjDiameter G n = conjugacyDiameter G := by
  apply le_antisymm (boundedConjDiameter_le_conjugacyDiameter G n)
  refine iSup₂_le fun S hS ↦ ?_
  obtain ⟨T, hTS, hT⟩ := h S hS
  exact (conjDiamSet_anti hTS hT.2.2).trans
    (le_iSup₂ (f := fun U (_ : U ∈ normalGenSetsBounded G n) ↦ conjDiamSet U) T hT)

private lemma mem_normalGenSetsBounded_image_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {n : ℕ} {S : Set G} (hS : S ∈ normalGenSetsBounded G n) :
    e '' S ∈ normalGenSetsBounded H n :=
  ⟨hS.1.image e, by rw [Set.ncard_image_of_injective S e.injective]; exact hS.2.1,
    hS.2.2.map_mulEquiv e⟩

private lemma mem_normalGenSets_image_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {S : Set G} (hS : S ∈ normalGenSets G) : e '' S ∈ normalGenSets H :=
  ⟨hS.1.image e, hS.2.map_mulEquiv e⟩

/-- Isomorphic groups have the same $n$-bounded conjugacy diameter $\Delta_n$. -/
theorem boundedConjDiameter_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) (n : ℕ) :
    boundedConjDiameter G n = boundedConjDiameter H n := by
  apply le_antisymm
  · refine iSup₂_le fun S hS ↦ ?_
    rw [← conjDiamSet_map_mulEquiv e S]
    exact le_iSup₂ (f := fun U (_ : U ∈ normalGenSetsBounded H n) ↦ conjDiamSet U) (e '' S)
      (mem_normalGenSetsBounded_image_mulEquiv e hS)
  · refine iSup₂_le fun T hT ↦ ?_
    rw [← conjDiamSet_map_mulEquiv e.symm T]
    exact le_iSup₂ (f := fun U (_ : U ∈ normalGenSetsBounded G n) ↦ conjDiamSet U) (e.symm '' T)
      (mem_normalGenSetsBounded_image_mulEquiv e.symm hT)

/-- Isomorphic groups have the same conjugacy diameter $\Delta$. -/
theorem conjugacyDiameter_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    conjugacyDiameter G = conjugacyDiameter H := by
  apply le_antisymm
  · refine iSup₂_le fun S hS ↦ ?_
    rw [← conjDiamSet_map_mulEquiv e S]
    exact le_iSup₂ (f := fun U (_ : U ∈ normalGenSets H) ↦ conjDiamSet U) (e '' S)
      (mem_normalGenSets_image_mulEquiv e hS)
  · refine iSup₂_le fun T hT ↦ ?_
    rw [← conjDiamSet_map_mulEquiv e.symm T]
    exact le_iSup₂ (f := fun U (_ : U ∈ normalGenSets G) ↦ conjDiamSet U) (e.symm '' T)
      (mem_normalGenSets_image_mulEquiv e.symm hT)

private lemma conjLength_le_card_of_finite {G : Type*} [Group G] [Fintype G] {S : Set G}
    (hS : NormallyGenerates S) (g : G) : conjLength S g ≤ Fintype.card G := by
  classical
  obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength
    (mem_closure_conjSymm_of_normallyGenerates hS g)
  have hle : w.length ≤ Fintype.card G := by
    by_contra! hgt
    let f : Fin (w.length + 1) → G := fun i ↦ (w.take i.val).prod
    have hcard : Fintype.card G < Fintype.card (Fin (w.length + 1)) := by
      simp only [Fintype.card_fin]; omega
    obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm hfeq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    let w' : List G := w.take i.val ++ w.drop j.val
    have hw' : Monoid.IsWordOver (conjSymm S) w' g := by
      refine ⟨fun a ha ↦ ?_, ?_⟩
      · exact (List.mem_append.mp ha).elim (fun h1 ↦ hw.1 a (List.mem_of_mem_take h1))
          (fun h2 ↦ hw.1 a (List.mem_of_mem_drop h2))
      · rw [List.prod_append]
        have hfeq' : (w.take i.val).prod = (w.take j.val).prod := hfeq
        rw [hfeq', ← List.prod_append, List.take_append_drop, hw.2]
    have hshort : w'.length < w.length := by
      simp only [w', List.length_append, List.length_take, List.length_drop]
      have hi : i.val < j.val := hlt
      have hj : j.val ≤ w.length := Nat.lt_succ_iff.mp j.isLt
      omega
    have hmin : w.length ≤ w'.length := hlen.symm ▸ Monoid.setWordLength_le_length hw'
    omega
  rw [conjLength_def, ← hlen]; exact hle

/-- Every finite group is uniformly bounded. -/
theorem isUniformlyBounded_of_finite {G : Type*} [Group G] [Finite G] : IsUniformlyBounded G := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [isUniformlyBounded_iff]
  have hle : conjugacyDiameter G ≤ (Fintype.card G : ENat) :=
    iSup₂_le fun S hS ↦ conjDiamSet_le_iff.mpr fun g ↦
      Nat.cast_le.mpr (conjLength_le_card_of_finite hS.2 g)
  exact lt_of_le_of_lt hle (ENat.natCast_lt_top _)

/-- For a group $G$ admitting a finite normally generating subset $S \in \Gamma(G)$, $G$ is
bounded if and only if $\mathrm{diam}_S(G) < \infty$ (Kędra--Libman--Martin). -/
theorem isBoundedGroup_iff_conjDiamSet_lt_top {G : Type*} [Group G] {S : Set G}
    (hS : S ∈ normalGenSets G) : IsBoundedGroup G ↔ conjDiamSet S < ⊤ := by
  constructor
  · intro hbdd
    have hfin : normDiam (conjWordNorm S hS.2) < ⊤ :=
      hbdd (conjWordNorm S hS.2) (isConjInvariant_conjWordNorm S hS.2)
    obtain ⟨C, hC⟩ := (normDiam_lt_top_iff_bddAbove (conjWordNorm S hS.2)).mp hfin
    let N : ℕ := Nat.ceil (max C 0)
    have hle : conjDiamSet S ≤ (N : ENat) := conjDiamSet_le_iff.mpr fun g ↦ by
      have hgC : (conjLength S g : ℝ) ≤ C := hC ⟨g, rfl⟩
      have hgN : (conjLength S g : ℝ) ≤ (N : ℝ) :=
        hgC.trans ((le_max_left C 0).trans (Nat.le_ceil (max C 0)))
      exact Nat.cast_le.mpr (by exact_mod_cast hgN)
    exact lt_of_le_of_lt hle (ENat.natCast_lt_top N)
  · intro hdiam ν hν
    rw [lt_top_iff_ne_top] at hdiam
    let N : ℕ := (conjDiamSet S).toNat
    have hN : (N : ENat) = conjDiamSet S := ENat.natCast_toNat hdiam
    classical
    let C : ℝ := if hne : hS.1.toFinset.Nonempty then hS.1.toFinset.sup' hne ν else 0
    have hC_nonneg : 0 ≤ C := by
      dsimp only [C]; split_ifs with hne
      · obtain ⟨s, hs⟩ := hne; exact (apply_nonneg ν s).trans (Finset.le_sup' ν hs)
      · exact le_rfl
    have hC_bound : ∀ s ∈ S, ν s ≤ C := fun s hs ↦ by
      have hs' : s ∈ hS.1.toFinset := hS.1.mem_toFinset.mpr hs
      have hne : hS.1.toFinset.Nonempty := ⟨s, hs'⟩
      dsimp only [C]; split_ifs
      exact Finset.le_sup' ν hs'
    have hconj_bound : ∀ a ∈ conjSymm S, ν a ≤ C := by
      rintro a ⟨h, s, hs, rfl⟩
      have hconj_eq : ν (h⁻¹ * s * h) = ν s := hν.map_inv_mul_mul s h
      rw [hconj_eq]
      exact hs.elim (hC_bound s) fun hSi ↦ by rw [← map_inv_eq_map ν s]; exact hC_bound s⁻¹ hSi
    rw [normDiam_lt_top_iff_bddAbove]
    refine ⟨C * (N : ℝ), ?_⟩
    rintro _ ⟨g, rfl⟩
    have hgN : conjLength S g ≤ N :=
      Nat.cast_le.mp (hN.symm ▸ conjLength_le_conjDiamSet S g)
    obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength
      (mem_closure_conjSymm_of_normallyGenerates hS.2 g)
    have hword : ∀ u : List G, (∀ a ∈ u, a ∈ conjSymm S) → ν u.prod ≤ C * (u.length : ℝ) := by
      intro u hu; induction u with
      | nil => simp
      | cons a u ih =>
        rw [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        have ha : ν a ≤ C := hconj_bound a (hu a List.mem_cons_self)
        have hu' : ν u.prod ≤ C * (u.length : ℝ) := ih fun b hb ↦ hu b (List.mem_cons_of_mem a hb)
        linarith [map_mul_le_add ν a u.prod]
    have h1 : ν g ≤ C * (conjLength S g : ℝ) := by
      rw [conjLength_def, ← hlen, ← hw.2]; exact hword w hw.1
    exact h1.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hgN) hC_nonneg)

end ConjugacyDiameters

section Witnesses

private lemma zmodTwo_eq_one_or_ofAdd_one (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
  have hval : (Multiplicative.toAdd g).val = 0 ∨ (Multiplicative.toAdd g).val = 1 := by
    have hlt : (Multiplicative.toAdd g).val < 2 := ZMod.val_lt _
    omega
  rcases hval with h0 | h1
  · exact Or.inl (Multiplicative.toAdd.injective
      (by simpa using (ZMod.val_eq_zero (Multiplicative.toAdd g)).mp h0))
  · refine Or.inr (Multiplicative.toAdd.injective ?_)
    have hcast : ((Multiplicative.toAdd g).val : ZMod 2) = Multiplicative.toAdd g :=
      ZMod.natCast_zmod_val _
    rw [← hcast, h1]; simp

private lemma ofAdd_one_ne_one_zmodTwo :
    (Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2)) ≠ 1 := fun h ↦
  one_ne_zero (Multiplicative.ofAdd.injective (h.trans ofAdd_zero.symm))

/-- Concrete `[Nontrivial]` witness: the conjugacy diameter of `Multiplicative (ZMod 2)` is $1$. -/
theorem conjugacyDiameter_zmod_two :
    conjugacyDiameter (Multiplicative (ZMod 2)) = 1 := by
  apply le_antisymm
  · refine iSup₂_le fun S hS ↦ conjDiamSet_le_iff.mpr fun g ↦ ?_
    rcases zmodTwo_eq_one_or_ofAdd_one g with rfl | rfl
    · simp
    · have hmem : Multiplicative.ofAdd (1 : ZMod 2) ∈ S := by
        by_contra hnot
        have hsub : S ⊆ {1} := fun x hx ↦
          (zmodTwo_eq_one_or_ofAdd_one x).elim id fun h1 ↦ (hnot (h1 ▸ hx)).elim
        have hbot : Subgroup.normalClosure S = ⊥ := Subgroup.normalClosure_eq_bot_iff.mpr hsub
        have htop := hS.2
        rw [normallyGenerates_iff, hbot] at htop
        exact ofAdd_one_ne_one_zmodTwo (Subgroup.mem_bot.mp (htop.symm ▸ Subgroup.mem_top _))
      rw [conjLength_eq_one_of_mem_conjSymm (mem_conjSymm_of_mem hmem) ofAdd_one_ne_one_zmodTwo]
      exact le_rfl
  · let S : Set (Multiplicative (ZMod 2)) := {Multiplicative.ofAdd 1}
    have hS_gen : NormallyGenerates S := by
      rw [normallyGenerates_iff, eq_top_iff]
      intro g _
      rcases zmodTwo_eq_one_or_ofAdd_one g with rfl | rfl
      · exact Subgroup.one_mem _
      · exact Subgroup.subset_normalClosure (Set.mem_singleton _)
    have hS_mem : S ∈ normalGenSets (Multiplicative (ZMod 2)) := ⟨Set.finite_singleton _, hS_gen⟩
    have hlen1 : conjLength S (Multiplicative.ofAdd (1 : ZMod 2)) = 1 :=
      conjLength_eq_one_of_mem_conjSymm (mem_conjSymm_of_mem (Set.mem_singleton _))
        ofAdd_one_ne_one_zmodTwo
    have hdiam : (1 : ENat) ≤ conjDiamSet S := by
      rw [← Nat.cast_one, ← hlen1]; exact conjLength_le_conjDiamSet S (Multiplicative.ofAdd 1)
    exact hdiam.trans
      (le_iSup₂ (f := fun U (_ : U ∈ normalGenSets (Multiplicative (ZMod 2))) ↦ conjDiamSet U)
        S hS_mem)

private lemma conjLength_singleton_one_int (x : Multiplicative ℤ) :
    conjLength ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) x =
      (Multiplicative.toAdd x).natAbs := by
  have hconj : conjSymm ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) =
      intSymmetricGenSet := by
    ext y
    simp only [mem_conjSymm_iff, Set.mem_singleton_iff, mem_intSymmetricGenSet]
    constructor
    · rintro ⟨h, s, rfl | hs, rfl⟩
      · left; simp [mul_comm]
      · right
        have hs' : s = Multiplicative.ofAdd (-1 : ℤ) := by rw [← inv_inv s, hs, ← ofAdd_neg]
        subst hs'; simp [mul_comm]
    · rintro (rfl | rfl)
      · exact ⟨1, Multiplicative.ofAdd 1, Or.inl rfl, by simp⟩
      · exact ⟨1, Multiplicative.ofAdd (-1), Or.inr (by rw [← ofAdd_neg, neg_neg]), by simp⟩
  rw [conjLength_def, hconj,
    ← wordLength_eq_setWordLength_of_symm isSymmetricGeneratingSet_intSymmetricGenSet.inv_eq,
    wordLength_intSymmetricGenSet]

/-- Concrete `[Nontrivial]` witness: the conjugacy diameter of `Multiplicative ℤ` with respect to
`{1}` is infinite (`⊤`). -/
theorem conjDiamSet_singleton_one_int :
    conjDiamSet ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) = ⊤ := by
  by_contra hne
  let n : ℕ := (conjDiamSet ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ))).toNat
  have hn : (n : ENat) = conjDiamSet ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) :=
    ENat.natCast_toNat hne
  have hle : ((n + 1 : ℕ) : ENat) ≤ (n : ENat) := by
    rw [hn]
    have hlen : conjLength ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ))
        (Multiplicative.ofAdd ((n + 1 : ℕ) : ℤ)) = n + 1 := by
      rw [conjLength_singleton_one_int, toAdd_ofAdd, Int.natAbs_natCast]
    rw [← hlen]; exact conjLength_le_conjDiamSet _ _
  have hnat : n + 1 ≤ n := Nat.cast_le.mp hle
  omega

/-- Concrete `[Nontrivial]` witness: `Multiplicative ℤ` is not a bounded group. -/
theorem not_isBoundedGroup_multiplicative_int : ¬ IsBoundedGroup (Multiplicative ℤ) := by
  let S : Set (Multiplicative ℤ) := {Multiplicative.ofAdd (1 : ℤ)}
  have hS_gen : NormallyGenerates S := by
    rw [normallyGenerates_iff, eq_top_iff]
    intro x _
    have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ Subgroup.normalClosure S :=
      Subgroup.subset_normalClosure (Set.mem_singleton _)
    have hpow : (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd x = x := by
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
    exact hpow ▸ Subgroup.zpow_mem _ h1 (Multiplicative.toAdd x)
  have hS_mem : S ∈ normalGenSets (Multiplicative ℤ) := ⟨Set.finite_singleton _, hS_gen⟩
  rw [isBoundedGroup_iff_conjDiamSet_lt_top hS_mem, conjDiamSet_singleton_one_int]
  exact lt_irrefl ⊤

end Witnesses

end Group
