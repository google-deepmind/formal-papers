module

public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import PaperLib.LinearAlgebra.Projectivization.Spread
public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Projectivization.Collinear

import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Projective Incidence, Binary Projective Lines, and Line-Spreads

Foundational projective geometry for lines, hyperplanes, codimension-`2` subspaces, binary
(`ZMod 2`) projective incidence, and line-spreads in $\mathrm{PG}(n, q)$:
- Projective lines (`Projectivization.IsLine`, `Projectivization.Line`,
  `Projectivization.lineOfPoints`, `Projectivization.lineOfPoints_coe_eq_joinLine`), hyperplanes
  (`Projectivization.IsHyperplane`), and codimension-`2` subspaces (`Projectivization.IsCodimTwo`).
- The line–hyperplane intersection dichotomy
  (`Projectivization.IsLine.le_or_existsUnique_mem_inf_of_isHyperplane`) and the pencil count
  $q + 1$ of hyperplanes containing a codimension-`2` subspace
  (`Projectivization.natCard_isHyperplane_ge_of_isCodimTwo`).
- Explicit binary (`ZMod 2`) incidence formulas (`Projectivization.zmodTwo_mk_rep`,
  `Projectivization.zmodTwo_mk_eq_mk_iff`, `Projectivization.zmodTwo_mem_lineOfPoints_iff`,
  `Projectivization.zmodTwo_natCard_line`).
- Line-spreads (`Projectivization.IsLineSpread`), equivalence with vector-space `1`-spreads
  (`Projectivization.isLineSpread_iff_isSpread`, `Projectivization.isSpread_two_iff_isLineSpread`),
  parity and Segre's existence criterion (`Projectivization.IsLineSpread.even_finrank`,
  `Projectivization.IsLineSpread.odd_projectiveDim`,
  `Projectivization.exists_isLineSpread_iff_even_finrank`,
  `Projectivization.exists_isLineSpread_iff_odd`), spread cardinality
  $\sum_{i=0}^{(n+1)/2 - 1} q^{2i}$ (`Projectivization.IsLineSpread.natCard_eq`), and hyperplane
  intersection counts (`Projectivization.IsLineSpread.natCard_filter_le_hyperplane`,
  `Projectivization.IsLineSpread.natCard_filter_le_hyperplane_add`).
- An explicit line-spread witness `Projectivization.pgThreeTwoSpread` of size `5` in
  $\mathrm{PG}(3, 2)$ (`Projectivization.isLineSpread_pgThreeTwoSpread`,
  `Projectivization.natCard_pgThreeTwoSpread`,
  `Projectivization.natCard_filter_le_pgThreeTwoHyperplane`).

## Main declarations

- `Projectivization.IsLine`, `Projectivization.Line`, `Projectivization.lineOfPoints`,
  `Projectivization.lineOfPoints_coe_eq_joinLine`, `Projectivization.IsHyperplane`,
  `Projectivization.IsCodimTwo`: projective lines, join-line bridge, hyperplanes, and
  codimension-`2` subspaces.
- `Projectivization.IsLine.le_or_existsUnique_mem_inf_of_isHyperplane`,
  `Projectivization.natCard_isHyperplane_ge_of_isCodimTwo`: line–hyperplane dichotomy and
  hyperplane pencil enumeration around a codimension-`2` subspace.
- `Projectivization.zmodTwo_mk_rep`, `Projectivization.zmodTwo_mk_eq_mk_iff`,
  `Projectivization.zmodTwo_mem_lineOfPoints_iff`, `Projectivization.zmodTwo_natCard_line`:
  binary projective space incidence and `3`-point line cardinality.
- `Projectivization.IsLineSpread`, `Projectivization.isLineSpread_iff_isSpread`,
  `Projectivization.isSpread_two_iff_isLineSpread`, `Projectivization.IsLineSpread.even_finrank`,
  `Projectivization.IsLineSpread.odd_projectiveDim`,
  `Projectivization.exists_isLineSpread_iff_even_finrank`,
  `Projectivization.exists_isLineSpread_iff_odd`, `Projectivization.IsLineSpread.natCard_eq`,
  `Projectivization.IsLineSpread.natCard_filter_le_hyperplane`: line-spreads, vector-space spread
  equivalence, Segre dimension parity, spread size, and hyperplane intersection counts.
- `Projectivization.pgThreeTwoSpread`, `Projectivization.isLineSpread_pgThreeTwoSpread`,
  `Projectivization.natCard_pgThreeTwoSpread`,
  `Projectivization.natCard_filter_le_pgThreeTwoHyperplane`: concrete line-spread witness in
  $\mathrm{PG}(3, 2)$.

## References

* Philipp Heering, Vladislav Taranchuk, *Line-parallelisms of PG$(n, 2)$ from Preparata-like
  codes*, arXiv:2508.19901 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Projectivization

open scoped LinearAlgebra.Projectivization

section SubspacesAndIncidence

/-- A projective subspace `L : Projectivization.Subspace K V` is a *line*
(`Projectivization.IsLine`) if its underlying vector subspace has `K`-dimension `2`. -/
@[expose]
def IsLine {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (L : Projectivization.Subspace K V) : Prop :=
  Module.finrank K L.submodule = 2

/-- Definitional unfolding of `Projectivization.IsLine`. -/
lemma isLine_def {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (L : Projectivization.Subspace K V) :
    IsLine L = (Module.finrank K L.submodule = 2) :=
  rfl

/-- Characterization of `Projectivization.IsLine`. -/
@[simp, grind =]
lemma isLine_iff {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {L : Projectivization.Subspace K V} :
    IsLine L ↔ Module.finrank K L.submodule = 2 :=
  Iff.rfl

/-- A projective line `Projectivization.Line K V` is a projective subspace of vector-space
dimension `2`. -/
@[ext]
structure Line (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V] where
  /-- The underlying projective subspace. -/
  coe : Projectivization.Subspace K V
  /-- Proof that the underlying projective subspace has vector-space dimension `2`. -/
  isLine' : IsLine coe

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

instance : CoeOut (Line K V) (Projectivization.Subspace K V) where
  coe := Line.coe

instance : SetLike (Line K V) (ℙ K V) where
  coe L := L.coe
  coe_injective L₁ L₂ h := by
    ext1
    exact SetLike.coe_injective h

/-- The underlying projective subspace of a `Projectivization.Line` is a line. -/
lemma isLine_coe (L : Line K V) : IsLine L.coe :=
  L.isLine'

/-- Membership in a `Projectivization.Line` coincides with membership in its underlying projective
subspace. -/
@[simp]
lemma mem_coe_line (L : Line K V) (p : ℙ K V) : p ∈ L.coe ↔ p ∈ L :=
  Iff.rfl

/-- Point membership in a projective subspace `W` in terms of `p.submodule ≤ W.submodule`. -/
lemma mem_subspace_iff_submodule_le (W : Projectivization.Subspace K V) (p : ℙ K V) :
    p ∈ W ↔ p.submodule ≤ W.submodule := by
  simpa using Submodule.mem_projectivization_iff_submodule_le W.submodule p

/-- Point membership of `Projectivization.mk K v hv` in `S.projectivization`. -/
lemma mem_projectivization_iff (S : Submodule K V) (v : V) (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ S.projectivization ↔ v ∈ S := by
  rw [mem_subspace_iff_submodule_le, Subspace.submodule.apply_symm_apply, submodule_mk,
    Submodule.span_singleton_le_iff_mem]

/-- The unique projective line passing through two distinct points `p ≠ q` in `ℙ K V`. -/
@[expose]
noncomputable def lineOfPoints {p q : ℙ K V} (hpq : p ≠ q) : Line K V where
  coe := (Submodule.span K {p.rep, q.rep}).projectivization
  isLine' := by
    rw [isLine_iff, Subspace.submodule.apply_symm_apply, ← Matrix.range_cons_cons_empty _ _ ![]]
    have hli : LinearIndependent K ![p.rep, q.rep] := linearIndependent_pair_iff_ne.mpr hpq
    simpa using finrank_span_eq_card hli

/-- Definitional unfolding of `Projectivization.lineOfPoints`. -/
lemma lineOfPoints_def {p q : ℙ K V} (hpq : p ≠ q) :
    (lineOfPoints hpq).coe = (Submodule.span K {p.rep, q.rep}).projectivization :=
  rfl

/-- The first point lies on `Projectivization.lineOfPoints hpq`. -/
@[simp]
lemma mem_lineOfPoints_left {p q : ℙ K V} (hpq : p ≠ q) : p ∈ lineOfPoints hpq := by
  change p ∈ (lineOfPoints hpq).coe
  rw [lineOfPoints_def, Submodule.mem_projectivization_iff_submodule_le, p.submodule_eq]
  exact Submodule.span_mono (Set.singleton_subset_iff.mpr (by simp))

/-- The second point lies on `Projectivization.lineOfPoints hpq`. -/
@[simp]
lemma mem_lineOfPoints_right {p q : ℙ K V} (hpq : p ≠ q) : q ∈ lineOfPoints hpq := by
  change q ∈ (lineOfPoints hpq).coe
  rw [lineOfPoints_def, Submodule.mem_projectivization_iff_submodule_le, q.submodule_eq]
  exact Submodule.span_mono (Set.singleton_subset_iff.mpr (by simp))

/-- Uniqueness of the projective line containing two distinct points `p ≠ q`. -/
lemma lineOfPoints_unique {p q : ℙ K V} (hpq : p ≠ q) {L : Line K V}
    (hp : p ∈ L) (hq : q ∈ L) : L = lineOfPoints hpq := by
  ext1
  apply Subspace.submodule.injective
  rw [lineOfPoints_def, Subspace.submodule.apply_symm_apply]
  have hp' : p ∈ L.coe.submodule.projectivization := by simpa using hp
  have hq' : q ∈ L.coe.submodule.projectivization := by simpa using hq
  refine line_unique hpq L.coe.submodule (Submodule.span K {p.rep, q.rep}) L.isLine' ?_ hp' hq'
    ?_ ?_
  · rw [← Matrix.range_cons_cons_empty _ _ ![]]
    simpa using finrank_span_eq_card (linearIndependent_pair_iff_ne.mpr hpq)
  · rw [Submodule.mem_projectivization_iff_submodule_le, p.submodule_eq]
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr (by simp))
  · rw [Submodule.mem_projectivization_iff_submodule_le, q.submodule_eq]
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr (by simp))

/-- The underlying projective subspace of `Projectivization.lineOfPoints hpq` coincides with the
projective join `Projectivization.joinLine p q`. -/
theorem lineOfPoints_coe_eq_joinLine {p q : ℙ K V} (hpq : p ≠ q) :
    (lineOfPoints hpq).coe = joinLine p q := by
  apply Subspace.submodule.injective
  rw [lineOfPoints_def, Subspace.submodule.apply_symm_apply, joinLine_def,
    Subspace.submodule_span_eq_span_rep, Set.image_pair]

/-- A projective subspace `H : Projectivization.Subspace K V` is a *hyperplane*
(`Projectivization.IsHyperplane`) if `Module.finrank K H.submodule + 1 = Module.finrank K V`. -/
@[expose]
def IsHyperplane (H : Projectivization.Subspace K V) : Prop :=
  Module.finrank K H.submodule + 1 = Module.finrank K V

/-- Definitional unfolding of `Projectivization.IsHyperplane`. -/
lemma isHyperplane_def (H : Projectivization.Subspace K V) :
    IsHyperplane H = (Module.finrank K H.submodule + 1 = Module.finrank K V) :=
  rfl

/-- Characterization of `Projectivization.IsHyperplane`. -/
@[simp, grind =]
lemma isHyperplane_iff {H : Projectivization.Subspace K V} :
    IsHyperplane H ↔ Module.finrank K H.submodule + 1 = Module.finrank K V :=
  Iff.rfl

/-- A projective subspace `C : Projectivization.Subspace K V` has *codimension two*
(`Projectivization.IsCodimTwo`) if `Module.finrank K C.submodule + 2 = Module.finrank K V`. -/
@[expose]
def IsCodimTwo (C : Projectivization.Subspace K V) : Prop :=
  Module.finrank K C.submodule + 2 = Module.finrank K V

/-- Definitional unfolding of `Projectivization.IsCodimTwo`. -/
lemma isCodimTwo_def (C : Projectivization.Subspace K V) :
    IsCodimTwo C = (Module.finrank K C.submodule + 2 = Module.finrank K V) :=
  rfl

/-- Characterization of `Projectivization.IsCodimTwo`. -/
@[simp, grind =]
lemma isCodimTwo_iff {C : Projectivization.Subspace K V} :
    IsCodimTwo C ↔ Module.finrank K C.submodule + 2 = Module.finrank K V :=
  Iff.rfl

/-- **Line–Hyperplane Dichotomy**: in a finite-dimensional projective space over a division ring,
any line `L` and hyperplane `H` either satisfy `L ≤ H` or intersect in a unique point. -/
theorem IsLine.le_or_existsUnique_mem_inf_of_isHyperplane
    {L H : Projectivization.Subspace K V} [FiniteDimensional K V]
    (hL : IsLine L) (hH : IsHyperplane H) :
    L ≤ H ∨ ∃! p : ℙ K V, p ∈ L ∧ p ∈ H := by
  by_cases hLH : L ≤ H
  · exact Or.inl hLH
  · refine Or.inr ?_
    have hnot : ¬ L.submodule ≤ H.submodule := fun h ↦ hLH (Subspace.submodule.le_iff_le.mp h)
    have hlt : Module.finrank K H.submodule < Module.finrank K ↥(L.submodule ⊔ H.submodule) := by
      refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_right ?_)
      intro heq
      exact hnot (heq ▸ le_sup_left)
    have hle_V : Module.finrank K ↥(L.submodule ⊔ H.submodule) ≤ Module.finrank K V :=
      Submodule.finrank_le _
    have hsup : Module.finrank K ↥(L.submodule ⊔ H.submodule) = Module.finrank K V := by
      rw [isHyperplane_iff] at hH
      omega
    have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq L.submodule H.submodule
    rw [hsup, isLine_iff.mp hL, ← isHyperplane_iff.mp hH] at hdim_sum
    have hinf : Module.finrank K ↥(L.submodule ⊓ H.submodule) = 1 := by omega
    refine ⟨mk'' (L.submodule ⊓ H.submodule) hinf, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_subspace_iff_submodule_le, submodule_mk'']
      exact inf_le_left
    · rw [mem_subspace_iff_submodule_le, submodule_mk'']
      exact inf_le_right
    · intro q ⟨hqL, hqH⟩
      have hq_le : q.submodule ≤ L.submodule ⊓ H.submodule :=
        le_inf ((mem_subspace_iff_submodule_le L q).mp hqL)
          ((mem_subspace_iff_submodule_le H q).mp hqH)
      have hq_eq : q.submodule = L.submodule ⊓ H.submodule :=
        Submodule.eq_of_le_of_finrank_eq hq_le (by rw [q.finrank_submodule, hinf])
      exact submodule_injective (hq_eq.trans (submodule_mk'' _ hinf).symm)

/-- Over a finite division ring `K` of cardinality `q = Nat.card K`, the number of hyperplanes
containing a given codimension-`2` subspace `C` is `q + 1`. -/
theorem natCard_isHyperplane_ge_of_isCodimTwo
    [Finite K] [FiniteDimensional K V] {C : Projectivization.Subspace K V}
    (hC : IsCodimTwo C) :
    Nat.card { H : Projectivization.Subspace K V // C ≤ H ∧ IsHyperplane H } =
      Nat.card K + 1 := by
  let Q := V ⧸ C.submodule
  have hfin_Q : Module.finrank K Q = 2 := by
    have hsum : Module.finrank K Q + Module.finrank K C.submodule = Module.finrank K V :=
      Submodule.finrank_quotient_add_finrank C.submodule
    rw [isCodimTwo_iff] at hC
    omega
  have hdim_map : ∀ {H : Projectivization.Subspace K V} (hCH : C ≤ H),
      Module.finrank K (H.submodule.map C.submodule.mkQ) + Module.finrank K C.submodule =
        Module.finrank K H.submodule := by
    intro H hCH
    let f : H.submodule →ₗ[K] Q := C.submodule.mkQ.comp H.submodule.subtype
    have hrange : LinearMap.range f = H.submodule.map C.submodule.mkQ := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    have hker : LinearMap.ker f = C.submodule.comap H.submodule.subtype := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    have hrk := LinearMap.finrank_range_add_finrank_ker f
    have hle_sub : C.submodule ≤ H.submodule := Subspace.submodule.le_iff_le.mpr hCH
    rw [hrange, hker, (Submodule.comapSubtypeEquivOfLe hle_sub).finrank_eq] at hrk
    exact hrk
  let e : { H : Projectivization.Subspace K V // C ≤ H ∧ IsHyperplane H } ≃
      { u : Submodule K Q // Module.finrank K u = 1 } :=
    { toFun := fun ⟨H, hCH, hH⟩ ↦ ⟨H.submodule.map C.submodule.mkQ, by
        have hm := hdim_map hCH
        have hH' := isHyperplane_iff.mp hH
        have hC' := isCodimTwo_iff.mp hC
        have hH1 : Module.finrank K H.submodule = Module.finrank K C.submodule + 1 :=
          Nat.add_right_cancel (by rw [hH', ← hC', add_assoc])
        exact Nat.add_right_cancel (hm.trans (hH1.trans (add_comm _ 1)))⟩
      invFun := fun ⟨u, hu⟩ ↦
        have hCu_sub : C.submodule ≤ u.comap C.submodule.mkQ := by
          intro x hx
          rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx]
          exact u.zero_mem
        have hCu : C ≤ (u.comap C.submodule.mkQ).projectivization := by
          rw [← Subspace.submodule.le_iff_le, Subspace.submodule.apply_symm_apply]
          exact hCu_sub
        ⟨(u.comap C.submodule.mkQ).projectivization, hCu, by
          have hsub_eq : ((u.comap C.submodule.mkQ).projectivization).submodule =
              u.comap C.submodule.mkQ := Subspace.submodule.apply_symm_apply _
          have hm := hdim_map hCu
          rw [hsub_eq, Submodule.map_comap_eq_of_surjective C.submodule.mkQ_surjective] at hm
          have hC' := isCodimTwo_iff.mp hC
          rw [isHyperplane_iff, hsub_eq, ← hm, ← hC', hu]
          ring⟩
      left_inv := fun ⟨H, hCH, _⟩ ↦ by
        ext1
        apply Subspace.submodule.injective
        dsimp only
        rw [Subspace.submodule.apply_symm_apply, Submodule.comap_map_eq, Submodule.ker_mkQ,
          sup_eq_left.mpr (Subspace.submodule.le_iff_le.mpr hCH)]
      right_inv := fun ⟨u, _⟩ ↦ by
        ext1
        dsimp only
        rw [Subspace.submodule.apply_symm_apply]
        exact Submodule.map_comap_eq_of_surjective C.submodule.mkQ_surjective u }
  rw [Nat.card_congr e, Submodule.natCard_finrank_eq (F := K) (V := Q) 1, hfin_Q]
  simp [qBinom_succ_succ]

end SubspacesAndIncidence

section BinaryProjective

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- Over `ZMod 2`, the canonical representative of `Projectivization.mk (ZMod 2) v hv` is `v`
itself. -/
@[simp]
lemma zmodTwo_mk_rep (v : V) (hv : v ≠ 0) :
    (Projectivization.mk (ZMod 2) v hv).rep = v := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep (ZMod 2) v hv
  have ha1 : a = 1 := Subsingleton.elim a 1
  simpa [ha1] using ha.symm

/-- Over `ZMod 2`, two nonzero vectors determine the same projective point if and only if they
are equal. -/
@[simp]
lemma zmodTwo_mk_eq_mk_iff (u v : V) (hu : u ≠ 0) (hv : v ≠ 0) :
    mk (ZMod 2) u hu = mk (ZMod 2) v hv ↔ u = v := by
  rw [mk_eq_mk_iff (ZMod 2) u v hu hv]
  constructor
  · rintro ⟨a, ha⟩
    have ha1 : a = 1 := Subsingleton.elim a 1
    simpa [ha1] using ha.symm
  · rintro rfl
    exact ⟨1, one_smul _ _⟩

/-- Over `ZMod 2`, a point `[w]` lies on the line through distinct points `[u]` and `[v]` if and
only if `w = u`, `w = v`, or `w = u + v`. -/
lemma zmodTwo_mem_lineOfPoints_iff {u v w : V} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (huv : mk (ZMod 2) u hu ≠ mk (ZMod 2) v hv) :
    mk (ZMod 2) w hw ∈ (lineOfPoints huv).coe ↔ w = u ∨ w = v ∨ w = u + v := by
  rw [lineOfPoints_def, Submodule.mem_projectivization_iff_submodule_le, submodule_mk,
    Submodule.span_singleton_le_iff_mem, zmodTwo_mk_rep, zmodTwo_mk_rep, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl <;> simp at hw ⊢
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
    · exact ⟨1, 1, by simp⟩

/-- Over `ZMod 2`, every projective line contains exactly `3` points. -/
theorem zmodTwo_natCard_line {L : Projectivization.Subspace (ZMod 2) V} (hL : IsLine L) :
    Nat.card L = 3 := by
  classical
  have hfin : Module.Finite (ZMod 2) L.submodule := Module.finite_of_finrank_eq_succ hL
  let b : Module.Basis (Fin 2) (ZMod 2) L.submodule :=
    Module.finBasisOfFinrankEq (ZMod 2) L.submodule hL
  let u : V := (b 0 : V)
  let v : V := (b 1 : V)
  have hu : u ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 0)
  have hv : v ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 1)
  have huv_ne : u ≠ v := Subtype.coe_injective.ne (b.injective.ne (by decide))
  have huv : mk (ZMod 2) u hu ≠ mk (ZMod 2) v hv :=
    mt (zmodTwo_mk_eq_mk_iff u v hu hv).mp huv_ne
  have hL_eq : L = (lineOfPoints huv).coe := by
    have hu_mem : mk (ZMod 2) u hu ∈ (⟨L, hL⟩ : Line (ZMod 2) V) :=
      (Subspace.mem_submodule_iff L hu).mp (b 0).property
    have hv_mem : mk (ZMod 2) v hv ∈ (⟨L, hL⟩ : Line (ZMod 2) V) :=
      (Subspace.mem_submodule_iff L hv).mp (b 1).property
    exact congrArg Line.coe (lineOfPoints_unique huv hu_mem hv_mem)
  have huv_add : u + v ≠ 0 := by
    intro h
    apply huv_ne
    calc u = u + (u + v) := by rw [h, add_zero]
      _ = (1 + 1 : ZMod 2) • u + v := by rw [add_smul, one_smul, add_assoc]
      _ = v := by
        have h2 : (1 + 1 : ZMod 2) = 0 := by decide
        rw [h2, zero_smul, zero_add]
  have hne1 : u ∉ ({v, u + v} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨huv_ne, fun h ↦ hv ?_⟩
    simpa using congrArg (· - u) h.symm
  have hne2 : v ∉ ({u + v} : Finset V) := by
    simp only [Finset.mem_singleton]
    intro h
    apply hu
    simpa using congrArg (· - v) h.symm
  let S : Finset V := {u, v, u + v}
  have hS_card : S.card = 3 := by
    rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2, Finset.card_singleton]
  have hmem_S : ∀ x ∈ S, x ≠ 0 := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  let e : ↥L ≃ ↥S :=
    { toFun := fun p ↦ ⟨p.val.rep, by
        have hp : mk (ZMod 2) p.val.rep p.val.rep_ne_zero ∈ (lineOfPoints huv).coe := by
          rw [mk_rep, ← hL_eq]
          exact p.property
        have hmem := (zmodTwo_mem_lineOfPoints_iff hu hv p.val.rep_ne_zero huv).mp hp
        simpa [S] using hmem⟩
      invFun := fun x ↦ ⟨mk (ZMod 2) x.val (hmem_S x.val x.property), by
        have hx : x.val ∈ S := x.property
        rw [hL_eq, zmodTwo_mem_lineOfPoints_iff hu hv (hmem_S x.val x.property) huv]
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        exact hx⟩
      left_inv := fun p ↦ by
        ext1
        exact mk_rep p.val
      right_inv := fun x ↦ by
        ext1
        exact zmodTwo_mk_rep x.val (hmem_S x.val x.property) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hS_card]

end BinaryProjective

section LineSpreads

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- A set `S : Set (Projectivization.Subspace K V)` of projective subspaces is a *line-spread*
(`Projectivization.IsLineSpread`) if every element of `S` is a line and every point of `ℙ K V`
lies on a unique line in `S`. -/
@[expose]
def IsLineSpread (S : Set (Projectivization.Subspace K V)) : Prop :=
  (∀ L ∈ S, IsLine L) ∧ ∀ p : ℙ K V, ∃! L ∈ S, p ∈ L

/-- Definitional unfolding of `Projectivization.IsLineSpread`. -/
lemma isLineSpread_def (S : Set (Projectivization.Subspace K V)) :
    IsLineSpread S = ((∀ L ∈ S, IsLine L) ∧ ∀ p : ℙ K V, ∃! L ∈ S, p ∈ L) :=
  rfl

/-- Characterization of `Projectivization.IsLineSpread`. -/
@[simp, grind =]
lemma isLineSpread_iff {S : Set (Projectivization.Subspace K V)} :
    IsLineSpread S ↔ (∀ L ∈ S, IsLine L) ∧ ∀ p : ℙ K V, ∃! L ∈ S, p ∈ L :=
  Iff.rfl

/-- Every member of a line-spread is a projective line. -/
lemma IsLineSpread.isLine {S : Set (Projectivization.Subspace K V)} (hS : IsLineSpread S)
    {L : Projectivization.Subspace K V} (hL : L ∈ S) : IsLine L :=
  hS.1 L hL

/-- Every point of `ℙ K V` lies on a unique line in a line-spread `S`. -/
lemma IsLineSpread.existsUnique_mem {S : Set (Projectivization.Subspace K V)}
    (hS : IsLineSpread S) (p : ℙ K V) : ∃! L ∈ S, p ∈ L :=
  hS.2 p

/-- Distinct lines in a line-spread have disjoint point sets. -/
lemma IsLineSpread.pairwiseDisjoint {S : Set (Projectivization.Subspace K V)}
    (hS : IsLineSpread S) :
    S.PairwiseDisjoint (fun L : Projectivization.Subspace K V ↦ (L : Set (ℙ K V))) := by
  intro L₁ hL₁ L₂ hL₂ hne
  change Disjoint (L₁ : Set (ℙ K V)) L₂
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  exact hne ((hS.existsUnique_mem p).unique ⟨hL₁, hp₁⟩ ⟨hL₂, hp₂⟩)

/-- Two distinct lines in a line-spread are disjoint in the lattice of projective subspaces. -/
lemma IsLineSpread.disjoint_of_ne {S : Set (Projectivization.Subspace K V)} (hS : IsLineSpread S)
    {L₁ L₂ : Projectivization.Subspace K V} (hL₁ : L₁ ∈ S) (hL₂ : L₂ ∈ S) (hne : L₁ ≠ L₂) :
    Disjoint L₁ L₂ := by
  rw [disjoint_iff, ← SetLike.coe_set_eq, Subspace.bot_coe, Set.eq_empty_iff_forall_notMem]
  intro p hp
  have hp₁ : p ∈ L₁ := (inf_le_left : L₁ ⊓ L₂ ≤ L₁) hp
  have hp₂ : p ∈ L₂ := (inf_le_right : L₁ ⊓ L₂ ≤ L₂) hp
  exact hne ((hS.existsUnique_mem p).unique ⟨hL₁, hp₁⟩ ⟨hL₂, hp₂⟩)

/-- A family `S` of projective subspaces of `ℙ K V` is a line-spread (`IsLineSpread S`) if and
only if the corresponding family `Subspace.submodule '' S` of `K`-submodules of `V` is a
vector-space `1`-spread (`IsSpread 2`). -/
theorem isLineSpread_iff_isSpread {S : Set (Projectivization.Subspace K V)} :
    IsLineSpread S ↔ IsSpread 2 (Subspace.submodule '' S) := by
  rw [isLineSpread_iff, isSpread_iff, isPartialSpread_iff]
  constructor
  · rintro ⟨hdim, hcov⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨L, hL, rfl⟩
      exact isLine_iff.mp (hdim L hL)
    · rintro _ ⟨L₁, hL₁, rfl⟩ _ ⟨L₂, hL₂, rfl⟩ hne
      have hneL : L₁ ≠ L₂ := fun h ↦ hne (congrArg Subspace.submodule h)
      rw [Submodule.disjoint_def]
      intro v hv₁ hv₂
      by_contra hv0
      exact hneL ((hcov (mk K v hv0)).unique
        ⟨hL₁, (Subspace.mem_submodule_iff L₁ hv0).mp hv₁⟩
        ⟨hL₂, (Subspace.mem_submodule_iff L₂ hv0).mp hv₂⟩)
    · intro v hv
      obtain ⟨L, ⟨hLS, hpL⟩, _⟩ := hcov (mk K v hv)
      exact ⟨L.submodule, ⟨L, hLS, rfl⟩, (Subspace.mem_submodule_iff L hv).mpr hpL⟩
  · rintro ⟨⟨hdim, hdisj⟩, hcov⟩
    refine ⟨fun L hL ↦ isLine_iff.mpr (hdim L.submodule ⟨L, hL, rfl⟩), fun p ↦ ?_⟩
    induction p using Projectivization.ind with | h v hv =>
    obtain ⟨U, ⟨L, hLS, rfl⟩, hvL⟩ := hcov v hv
    refine ⟨L, ⟨hLS, (Subspace.mem_submodule_iff L hv).mp hvL⟩, ?_⟩
    rintro L' ⟨hL'S, hpL'⟩
    by_contra hne
    have hne_sub : L'.submodule ≠ L.submodule := Subspace.submodule.injective.ne hne
    have hd := hdisj ⟨L', hL'S, rfl⟩ ⟨L, hLS, rfl⟩ hne_sub
    exact hv (Submodule.disjoint_def.mp hd v ((Subspace.mem_submodule_iff L' hv).mpr hpL') hvL)

/-- A family `T` of `K`-submodules of `V` is a vector-space `1`-spread (`IsSpread 2 T`) if and
only if its projectivization image `Submodule.projectivization '' T` is a projective line-spread
(`IsLineSpread`). -/
theorem isSpread_two_iff_isLineSpread {T : Set (Submodule K V)} :
    IsSpread 2 T ↔ IsLineSpread (Submodule.projectivization '' T) := by
  have himg : Subspace.submodule '' (Submodule.projectivization '' T) = T := by
    ext U
    simp
  rw [isLineSpread_iff_isSpread, himg]

private lemma natCard_subspace [Finite K] [FiniteDimensional K V]
    (W : Projectivization.Subspace K V) :
    Nat.card W = ∑ i ∈ Finset.range (Module.finrank K W.submodule), Nat.card K ^ i := by
  let e : ℙ K W.submodule ≃ ↥W :=
    { toFun := fun p ↦
        ⟨Projectivization.map W.submodule.subtype W.submodule.injective_subtype p, by
          induction p using Projectivization.ind with | h v hv =>
          rw [map_mk, ← Subspace.mem_submodule_iff]
          exact v.property⟩
      invFun := fun p ↦
        mk K ⟨p.val.rep, (Subspace.mem_submodule_iff W p.val.rep_ne_zero).mpr
          (by rw [mk_rep]; exact p.property)⟩ (fun h ↦ p.val.rep_ne_zero (congrArg Subtype.val h))
      left_inv := fun p ↦ by
        induction p using Projectivization.ind with | h v hv =>
        dsimp only
        obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K (v : V) (Subtype.coe_injective.ne hv)
        rw [mk_eq_mk_iff]
        refine ⟨a, Subtype.ext ?_⟩
        exact ha
      right_inv := fun p ↦ by
        ext1
        dsimp only
        rw [map_mk]
        exact mk_rep p.val }
  have hfin_W : FiniteDimensional K W.submodule := inferInstance
  rw [← Nat.card_congr e, Nat.card_congr (equivSubmodule K W.submodule),
    Submodule.natCard_finrank_eq (F := K) (V := W.submodule) 1, qBinom_one_right]

private lemma natCard_projectivization [Finite K] [FiniteDimensional K V] :
    Nat.card (ℙ K V) = ∑ i ∈ Finset.range (Module.finrank K V), Nat.card K ^ i := by
  let e : ℙ K V ≃ ↥(⊤ : Projectivization.Subspace K V) :=
    { toFun := fun p ↦ ⟨p, (mem_subspace_iff_submodule_le ⊤ p).mpr
        (by rw [Subspace.submodule.map_top]; exact le_top)⟩
      invFun := fun p ↦ p.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, natCard_subspace, Subspace.submodule.map_top, finrank_top]

private lemma natCard_line [Finite K] [FiniteDimensional K V]
    {L : Projectivization.Subspace K V} (hL : IsLine L) :
    Nat.card L = Nat.card K + 1 := by
  rw [natCard_subspace, isLine_iff.mp hL, Finset.sum_range_succ, Finset.sum_range_one, pow_zero,
    pow_one, add_comm]

private lemma natCard_hyperplane [Finite K] [FiniteDimensional K V]
    {H : Projectivization.Subspace K V} (hH : IsHyperplane H) :
    Nat.card H = qBinom (Nat.card K) (Module.finrank K V - 1) 1 := by
  rw [natCard_subspace, qBinom_one_right, (by rw [isHyperplane_iff] at hH; omega :
    Module.finrank K H.submodule = Module.finrank K V - 1)]

private lemma sum_range_two_mul (q k : ℕ) :
    (∑ i ∈ Finset.range k, q ^ (2 * i)) * (q + 1) = ∑ j ∈ Finset.range (2 * k), q ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih, (by omega : 2 * (k + 1) = 2 * k + 1 + 1),
      Finset.sum_range_succ, Finset.sum_range_succ, pow_succ, add_assoc]
    ring

private lemma finite_subspace_set [Finite K] [FiniteDimensional K V]
    (S : Set (Projectivization.Subspace K V)) : Finite S := by
  have : Finite V := Module.finite_of_finite K
  have : Finite (Submodule K V) := inferInstance
  have : Finite (Projectivization.Subspace K V) :=
    Finite.of_injective Subspace.submodule Subspace.submodule.injective
  exact Subtype.finite

private lemma natCard_projectivization_eq_of_isLineSpread [Finite K] [FiniteDimensional K V]
    {S : Set (Projectivization.Subspace K V)} (hS : IsLineSpread S) :
    Nat.card (ℙ K V) = Nat.card S * (Nat.card K + 1) := by
  classical
  have : Finite V := Module.finite_of_finite K
  have : Finite S := finite_subspace_set S
  cases nonempty_fintype S
  let e : (Σ L : S, ↥L.val) ≃ ℙ K V :=
    { toFun := fun ⟨_, p⟩ ↦ p.val
      invFun := fun p ↦
        ⟨⟨(hS.existsUnique_mem p).choose, (hS.existsUnique_mem p).choose_spec.1.1⟩,
          ⟨p, (hS.existsUnique_mem p).choose_spec.1.2⟩⟩
      left_inv := fun ⟨⟨L, hL⟩, ⟨p, hp⟩⟩ ↦ by
        have huniq := (hS.existsUnique_mem p).choose_spec.2 L ⟨hL, hp⟩
        subst huniq
        rfl
      right_inv := fun _ ↦ rfl }
  rw [← Nat.card_congr e, Nat.card_sigma, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  exact natCard_line (hS.isLine L.property)

/-- Over a finite division ring `K`, if a finite-dimensional projective space `ℙ K V` admits a
line-spread, then `Module.finrank K V` is even. -/
theorem IsLineSpread.even_finrank [Finite K] [FiniteDimensional K V]
    {S : Set (Projectivization.Subspace K V)} (hS : IsLineSpread S) :
    Even (Module.finrank K V) := by
  by_contra hodd
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd
  have hcard := natCard_projectivization_eq_of_isLineSpread hS
  rw [natCard_projectivization, hk, Finset.sum_range_succ, ← sum_range_two_mul] at hcard
  set q := Nat.card K
  have hq : 1 < q := Finite.one_lt_card
  have h1 : q + 1 ∣ (∑ i ∈ Finset.range k, q ^ (2 * i)) * (q + 1) + q ^ (2 * k) :=
    hcard ▸ dvd_mul_left (q + 1) (Nat.card S)
  have hdvd : q + 1 ∣ q ^ (2 * k) := (Nat.dvd_add_right ⟨_, mul_comm _ _⟩).mp h1
  have hcop : Nat.Coprime (q ^ (2 * k)) (q + 1) :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right q)).pow_left (2 * k)
  have hdvd1 : q + 1 ∣ Nat.gcd (q + 1) (q ^ (2 * k)) := Nat.dvd_gcd dvd_rfl hdvd
  rw [hcop.symm.gcd_eq_one] at hdvd1
  have hq1 : q + 1 = 1 := Nat.eq_one_of_dvd_one hdvd1
  omega

/-- Over a finite division ring `K`, if `ℙ K V` of projective dimension `n`
(`Module.finrank K V = n + 1`) admits a line-spread, then `n` is odd. -/
theorem IsLineSpread.odd_projectiveDim [Finite K] [FiniteDimensional K V]
    {S : Set (Projectivization.Subspace K V)} (hS : IsLineSpread S)
    {n : ℕ} (hn : Module.finrank K V = n + 1) : Odd n := by
  obtain ⟨k, hk⟩ := hS.even_finrank
  refine ⟨k - 1, ?_⟩
  omega

/-- Over a finite division ring `K` of cardinality `q = Nat.card K`, any line-spread `S` in
`ℙ K V` (with `Module.finrank K V = n + 1`) has cardinality
`∑ i ∈ Finset.range ((n + 1) / 2), q ^ (2 * i)`. -/
theorem IsLineSpread.natCard_eq [Finite K] [FiniteDimensional K V]
    {S : Set (Projectivization.Subspace K V)} (hS : IsLineSpread S)
    {n : ℕ} (hn : Module.finrank K V = n + 1) :
    Nat.card S = ∑ i ∈ Finset.range ((n + 1) / 2), Nat.card K ^ (2 * i) := by
  obtain ⟨k, hk⟩ := hS.even_finrank
  have hk_eq : k = (n + 1) / 2 := by omega
  have hcard := natCard_projectivization_eq_of_isLineSpread hS
  rw [natCard_projectivization, hk, ← two_mul, ← sum_range_two_mul] at hcard
  have hpos : 0 < Nat.card K + 1 := Nat.succ_pos _
  rw [← hk_eq]
  exact Nat.eq_of_mul_eq_mul_right hpos hcard.symm

private lemma natCard_hyperplane_eq_of_isLineSpread [Finite K] [FiniteDimensional K V]
    {S : Set (Projectivization.Subspace K V)} (hS : IsLineSpread S)
    {H : Projectivization.Subspace K V} (hH : IsHyperplane H) :
    Nat.card H =
      Nat.card { L : Projectivization.Subspace K V // L ∈ S ∧ L ≤ H } * Nat.card K +
        Nat.card S := by
  classical
  have : Finite V := Module.finite_of_finite K
  have : Finite S := finite_subspace_set S
  cases nonempty_fintype S
  let e : (Σ L : S, { p : ℙ K V // p ∈ H ∧ p ∈ L.val }) ≃ ↥H :=
    { toFun := fun ⟨_, p⟩ ↦ ⟨p.val, p.property.1⟩
      invFun := fun p ↦
        ⟨⟨(hS.existsUnique_mem p.val).choose, (hS.existsUnique_mem p.val).choose_spec.1.1⟩,
          ⟨p.val, p.property, (hS.existsUnique_mem p.val).choose_spec.1.2⟩⟩
      left_inv := fun ⟨⟨L, hL⟩, ⟨p, hpH, hpL⟩⟩ ↦ by
        have huniq := (hS.existsUnique_mem p).choose_spec.2 L ⟨hL, hpL⟩
        subst huniq
        rfl
      right_inv := fun _ ↦ rfl }
  have hcardH : Nat.card H =
      ∑ L : S, Nat.card { p : ℙ K V // p ∈ H ∧ p ∈ L.val } := by
    rw [← Nat.card_congr e, Nat.card_sigma]
  rw [hcardH, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset S) (fun L ↦ L.val ≤ H)]
  have hsum1 : ∑ L ∈ (Finset.univ : Finset S).filter (fun L ↦ L.val ≤ H),
      Nat.card { p : ℙ K V // p ∈ H ∧ p ∈ L.val } =
      ((Finset.univ : Finset S).filter (fun L ↦ L.val ≤ H)).card * (Nat.card K + 1) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL
    let eL : { p : ℙ K V // p ∈ H ∧ p ∈ L.val } ≃ ↥L.val :=
      { toFun := fun p ↦ ⟨p.val, p.property.2⟩
        invFun := fun p ↦ ⟨p.val, hL p.property, p.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eL, natCard_line (hS.isLine L.property)]
  have hsum2 : ∑ L ∈ (Finset.univ : Finset S).filter (fun L ↦ ¬ L.val ≤ H),
      Nat.card { p : ℙ K V // p ∈ H ∧ p ∈ L.val } =
      ((Finset.univ : Finset S).filter (fun L ↦ ¬ L.val ≤ H)).card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL
    rcases (hS.isLine L.property).le_or_existsUnique_mem_inf_of_isHyperplane hH with hle | huniq
    · exact absurd hle hL
    · obtain ⟨p₀, ⟨hp₀L, hp₀H⟩, hp₀_uniq⟩ := huniq
      have : Unique { p : ℙ K V // p ∈ H ∧ p ∈ L.val } :=
        { default := ⟨p₀, hp₀H, hp₀L⟩
          uniq := fun ⟨p, hpH, hpL⟩ ↦ Subtype.ext (hp₀_uniq p ⟨hpL, hpH⟩) }
      exact Nat.card_unique
  let eSub : { L : Projectivization.Subspace K V // L ∈ S ∧ L ≤ H } ≃
      { L : S // L.val ≤ H } :=
    { toFun := fun ⟨L, hLS, hLH⟩ ↦ ⟨⟨L, hLS⟩, hLH⟩
      invFun := fun ⟨⟨L, hLS⟩, hLH⟩ ↦ ⟨L, hLS, hLH⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hs : ((Finset.univ : Finset S).filter (fun L ↦ L.val ≤ H)).card =
      Nat.card { L : Projectivization.Subspace K V // L ∈ S ∧ L ≤ H } := by
    rw [Nat.card_congr eSub, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have htot : ((Finset.univ : Finset S).filter (fun L ↦ L.val ≤ H)).card +
      ((Finset.univ : Finset S).filter (fun L ↦ ¬ L.val ≤ H)).card = Nat.card S := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Nat.card_eq_fintype_card]
  rw [hsum1, hsum2, hs]
  set s := Nat.card { L : Projectivization.Subspace K V // L ∈ S ∧ L ≤ H }
  have hle_S : s ≤ Nat.card S := by omega
  have hnot_s : ((Finset.univ : Finset S).filter (fun L ↦ ¬ L.val ≤ H)).card = Nat.card S - s := by
    omega
  rw [hnot_s]
  zify [hle_S]
  ring

/-- Over a finite division ring `K` of cardinality `q = Nat.card K`, for any line-spread `S` in
`ℙ K V` (with `Module.finrank K V = n + 1` and `1 ≤ n`) and any hyperplane `H`, the number of
lines of `S` contained in `H` is `∑ i ∈ Finset.range ((n - 1) / 2), q ^ (2 * i)`. -/
theorem IsLineSpread.natCard_filter_le_hyperplane [Finite K] [FiniteDimensional K V]
    {S : Set (Projectivization.Subspace K V)} (hS : IsLineSpread S)
    {H : Projectivization.Subspace K V} (hH : IsHyperplane H)
    {n : ℕ} (hn : Module.finrank K V = n + 1) (hn1 : 1 ≤ n) :
    Nat.card { L : Projectivization.Subspace K V // L ∈ S ∧ L ≤ H } =
      ∑ i ∈ Finset.range ((n - 1) / 2), Nat.card K ^ (2 * i) := by
  obtain ⟨m, hm⟩ := hS.odd_projectiveDim hn
  have hm_eq : m = (n - 1) / 2 := by omega
  have hm1_eq : m + 1 = (n + 1) / 2 := by omega
  set q := Nat.card K
  set s := Nat.card { L : Projectivization.Subspace K V // L ∈ S ∧ L ≤ H }
  have hcardV := natCard_projectivization_eq_of_isLineSpread hS
  rw [natCard_projectivization, hn, Finset.sum_range_succ', pow_zero, add_comm _ 1] at hcardV
  have hsum_shift : ∑ x ∈ Finset.range n, q ^ (x + 1) = q * Nat.card H := by
    rw [natCard_hyperplane hH, (by omega : Module.finrank K V - 1 = n), qBinom_one_right,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ']
  rw [hsum_shift] at hcardV
  have hcardH := natCard_hyperplane_eq_of_isLineSpread hS hH
  have hS_card := hS.natCard_eq hn
  rw [← hm1_eq, Finset.sum_range_succ', pow_zero, add_comm _ 1] at hS_card
  have hS_shift : ∑ x ∈ Finset.range m, q ^ (2 * (x + 1)) =
      q ^ 2 * ∑ x ∈ Finset.range m, q ^ (2 * x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_add, mul_one, pow_add, mul_comm]
  rw [hS_shift] at hS_card
  have hsq : s * q ^ 2 = (∑ x ∈ Finset.range m, q ^ (2 * x)) * q ^ 2 := by
    nlinarith
  have hq_pos : 0 < q ^ 2 := pow_pos Finite.card_pos 2
  rw [← hm_eq]
  exact Nat.eq_of_mul_eq_mul_right hq_pos hsq

/-- When `3 ≤ n` (`Module.finrank K V = n + 1`), the number of lines in a line-spread `S`
contained in a hyperplane `H` plus `Nat.card K ^ (n - 1)` equals `Nat.card S`. -/
theorem IsLineSpread.natCard_filter_le_hyperplane_add [Finite K] [FiniteDimensional K V]
    {S : Set (Projectivization.Subspace K V)} (hS : IsLineSpread S)
    {H : Projectivization.Subspace K V} (hH : IsHyperplane H)
    {n : ℕ} (hn : Module.finrank K V = n + 1) (hn3 : 3 ≤ n) :
    Nat.card { L : Projectivization.Subspace K V // L ∈ S ∧ L ≤ H } + Nat.card K ^ (n - 1) =
      Nat.card S := by
  obtain ⟨m, hm⟩ := hS.odd_projectiveDim hn
  have hm_pos : 1 ≤ m := by omega
  have hm_eq : m = (n - 1) / 2 := by omega
  have hm1_eq : m + 1 = (n + 1) / 2 := by omega
  have h2m : 2 * m = n - 1 := by omega
  rw [hS.natCard_filter_le_hyperplane hH hn (by omega), hS.natCard_eq hn, ← hm_eq, ← hm1_eq,
    Finset.sum_range_succ, h2m]

end LineSpreads

section FiniteFieldExistence

/-- **Segre's criterion for line-spreads**: over a finite field `F`, a finite-dimensional
projective space `ℙ F V` admits a line-spread if and only if `Module.finrank F V` is even. -/
theorem exists_isLineSpread_iff_even_finrank {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] :
    (∃ S : Set (Projectivization.Subspace F V), IsLineSpread S) ↔ Even (Module.finrank F V) := by
  refine ⟨fun ⟨_, hS⟩ ↦ hS.even_finrank, fun heven ↦ ?_⟩
  obtain ⟨T, hT⟩ := (exists_isSpread_iff_dvd_finrank (F := F) (V := V) (t := 2) (by omega)).mpr
    (even_iff_two_dvd.mp heven)
  exact ⟨Submodule.projectivization '' T, isSpread_two_iff_isLineSpread.mp hT⟩

/-- Over a finite field `F`, a projective space `ℙ F V` of projective dimension `n`
(`Module.finrank F V = n + 1`) admits a line-spread if and only if `n` is odd. -/
theorem exists_isLineSpread_iff_odd {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {n : ℕ} (hn : Module.finrank F V = n + 1) :
    (∃ S : Set (Projectivization.Subspace F V), IsLineSpread S) ↔ Odd n := by
  rw [exists_isLineSpread_iff_even_finrank, hn]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, by omega⟩⟩

end FiniteFieldExistence

section ConcreteWitness

local instance instFactPrimeTwoWitness : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def vec4 (a b c d : ZMod 2) : Fin 4 → ZMod 2
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

private lemma eq_vec4 (v : Fin 4 → ZMod 2) : v = vec4 (v 0) (v 1) (v 2) (v 3) := by
  ext j
  fin_cases j <;> rfl

private def pgThreeTwoVec : Fin 5 → (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)
  | 0 => (vec4 1 0 0 0, vec4 0 1 0 0)
  | 1 => (vec4 0 0 1 0, vec4 0 0 0 1)
  | 2 => (vec4 1 0 1 0, vec4 0 1 0 1)
  | 3 => (vec4 1 0 0 1, vec4 0 1 1 1)
  | 4 => (vec4 1 0 1 1, vec4 0 1 1 0)

private def vec4Eq (u v : Fin 4 → ZMod 2) : Bool :=
  u 0 == v 0 && u 1 == v 1 && u 2 == v 2 && u 3 == v 3

private lemma vec4Eq_iff (u v : Fin 4 → ZMod 2) : vec4Eq u v = true ↔ u = v := by
  simp only [vec4Eq, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    ext j
    fin_cases j <;> assumption
  · rintro rfl
    exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩

private def inPgThreeTwoLine (i : Fin 5) (v : Fin 4 → ZMod 2) : Bool :=
  vec4Eq v (pgThreeTwoVec i).1 || vec4Eq v (pgThreeTwoVec i).2 ||
    vec4Eq v ((pgThreeTwoVec i).1 + (pgThreeTwoVec i).2)

private lemma pgThreeTwo_cover_aux :
    ∀ a b c d : ZMod 2,
      vec4Eq (vec4 a b c d) 0 = false →
        ∃ i : Fin 5, inPgThreeTwoLine i (vec4 a b c d) = true := by
  decide

private lemma pgThreeTwo_cover (v : Fin 4 → ZMod 2) (hv : v ≠ 0) :
    ∃ i : Fin 5, inPgThreeTwoLine i v = true := by
  rw [eq_vec4 v] at hv ⊢
  have hne : vec4Eq (vec4 (v 0) (v 1) (v 2) (v 3)) 0 = false := by
    rw [Bool.eq_false_iff, ne_eq, vec4Eq_iff]
    exact hv
  exact pgThreeTwo_cover_aux (v 0) (v 1) (v 2) (v 3) hne

private lemma pgThreeTwo_unique_aux :
    ∀ i j : Fin 5, ∀ a b c d : ZMod 2,
      inPgThreeTwoLine i (vec4 a b c d) = true →
        inPgThreeTwoLine j (vec4 a b c d) = true → i = j := by
  decide

private lemma pgThreeTwo_unique (i j : Fin 5) (v : Fin 4 → ZMod 2)
    (hi : inPgThreeTwoLine i v = true) (hj : inPgThreeTwoLine j v = true) : i = j := by
  rw [eq_vec4 v] at hi hj
  exact pgThreeTwo_unique_aux i j (v 0) (v 1) (v 2) (v 3) hi hj

private lemma pgThreeTwo_nonzero_aux :
    ∀ i : Fin 5, ∀ a b c d : ZMod 2,
      inPgThreeTwoLine i (vec4 a b c d) = true →
        vec4Eq (vec4 a b c d) 0 = false := by
  decide

private lemma pgThreeTwo_nonzero (i : Fin 5) (v : Fin 4 → ZMod 2)
    (hi : inPgThreeTwoLine i v = true) : v ≠ 0 := by
  rw [eq_vec4 v] at hi ⊢
  have hne := pgThreeTwo_nonzero_aux i (v 0) (v 1) (v 2) (v 3) hi
  rwa [Bool.eq_false_iff, ne_eq, vec4Eq_iff] at hne

private lemma pgThreeTwo_pair_ne :
    ∀ i : Fin 5, vec4Eq (pgThreeTwoVec i).1 (pgThreeTwoVec i).2 = false := by
  decide

private lemma pgThreeTwo_left_mem :
    ∀ i : Fin 5, inPgThreeTwoLine i (pgThreeTwoVec i).1 = true := by
  decide

private lemma pgThreeTwo_right_mem :
    ∀ i : Fin 5, inPgThreeTwoLine i (pgThreeTwoVec i).2 = true := by
  decide

private noncomputable def pgThreeTwoSubspace (i : Fin 5) :
    Projectivization.Subspace (ZMod 2) (Fin 4 → ZMod 2) :=
  (Submodule.span (ZMod 2) {(pgThreeTwoVec i).1, (pgThreeTwoVec i).2}).projectivization

private lemma mem_pgThreeTwoSubspace_iff (i : Fin 5) (v : Fin 4 → ZMod 2) (hv : v ≠ 0) :
    mk (ZMod 2) v hv ∈ pgThreeTwoSubspace i ↔ inPgThreeTwoLine i v = true := by
  rw [pgThreeTwoSubspace, Submodule.mem_projectivization_iff_submodule_le, submodule_mk,
    Submodule.span_singleton_le_iff_mem, Submodule.mem_span_pair]
  have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  constructor
  · rintro ⟨a, b, rfl⟩
    rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl
    · simp only [zero_smul, add_zero, ne_eq, not_true_eq_false] at hv
    · simp [inPgThreeTwoLine, vec4Eq_iff]
    · simp [inPgThreeTwoLine, vec4Eq_iff]
    · simp [inPgThreeTwoLine, vec4Eq_iff]
  · intro h
    simp only [inPgThreeTwoLine, Bool.or_eq_true, vec4Eq_iff] at h
    rcases h with (rfl | rfl) | rfl
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
    · exact ⟨1, 1, by simp⟩

private lemma pgThreeTwoSubspace_injective : Function.Injective pgThreeTwoSubspace := by
  intro i j hij
  have hi_mem : inPgThreeTwoLine i (pgThreeTwoVec i).1 = true := pgThreeTwo_left_mem i
  have hv : (pgThreeTwoVec i).1 ≠ 0 := pgThreeTwo_nonzero i _ hi_mem
  have hmk : mk (ZMod 2) (pgThreeTwoVec i).1 hv ∈ pgThreeTwoSubspace j := by
    rw [← hij, mem_pgThreeTwoSubspace_iff]
    exact hi_mem
  exact pgThreeTwo_unique i j _ hi_mem ((mem_pgThreeTwoSubspace_iff j _ hv).mp hmk)

/-- An explicit line-spread of size `5` in `ℙ (ZMod 2) (Fin 4 → ZMod 2)` ($\mathrm{PG}(3, 2)$),
partitioning the `15` projective points into `5` pairwise disjoint projective lines. -/
noncomputable def pgThreeTwoSpread :
    Set (Projectivization.Subspace (ZMod 2) (Fin 4 → ZMod 2)) :=
  Set.range pgThreeTwoSubspace

/-- `Projectivization.pgThreeTwoSpread` is a valid line-spread in `ℙ (ZMod 2) (Fin 4 → ZMod 2)`.
-/
theorem isLineSpread_pgThreeTwoSpread : IsLineSpread pgThreeTwoSpread := by
  refine ⟨?_, fun p ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    have h1 : (pgThreeTwoVec i).1 ≠ 0 := pgThreeTwo_nonzero i _ (pgThreeTwo_left_mem i)
    have h2 : (pgThreeTwoVec i).2 ≠ 0 := pgThreeTwo_nonzero i _ (pgThreeTwo_right_mem i)
    have hne12 : (pgThreeTwoVec i).1 ≠ (pgThreeTwoVec i).2 :=
      (vec4Eq_iff _ _).not.mp (Bool.eq_false_iff.mp (pgThreeTwo_pair_ne i))
    have hpq : mk (ZMod 2) (pgThreeTwoVec i).1 h1 ≠ mk (ZMod 2) (pgThreeTwoVec i).2 h2 :=
      mt (zmodTwo_mk_eq_mk_iff _ _ h1 h2).mp hne12
    have hline_eq : pgThreeTwoSubspace i = (lineOfPoints hpq).coe := by
      rw [pgThreeTwoSubspace, lineOfPoints_def, zmodTwo_mk_rep, zmodTwo_mk_rep]
    rw [hline_eq]
    exact (lineOfPoints hpq).isLine'
  · obtain ⟨i, hi⟩ := pgThreeTwo_cover p.rep p.rep_ne_zero
    refine ⟨pgThreeTwoSubspace i, ⟨⟨i, rfl⟩, ?_⟩, ?_⟩
    · rw [← mk_rep p, mem_pgThreeTwoSubspace_iff]
      exact hi
    · rintro _ ⟨⟨j, rfl⟩, hpj⟩
      rw [← mk_rep p, mem_pgThreeTwoSubspace_iff] at hpj
      rw [pgThreeTwo_unique i j p.rep hi hpj]

/-- `Projectivization.pgThreeTwoSpread` contains exactly `5` lines. -/
theorem natCard_pgThreeTwoSpread : Nat.card pgThreeTwoSpread = 5 := by
  rw [pgThreeTwoSpread, Nat.card_range_of_injective pgThreeTwoSubspace_injective,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Every hyperplane of `ℙ (ZMod 2) (Fin 4 → ZMod 2)` contains a unique line of
`Projectivization.pgThreeTwoSpread`. -/
theorem natCard_filter_le_pgThreeTwoHyperplane
    {H : Projectivization.Subspace (ZMod 2) (Fin 4 → ZMod 2)} (hH : IsHyperplane H) :
    Nat.card { L : Projectivization.Subspace (ZMod 2) (Fin 4 → ZMod 2) //
      L ∈ pgThreeTwoSpread ∧ L ≤ H } = 1 := by
  have hfin : Module.finrank (ZMod 2) (Fin 4 → ZMod 2) = 3 + 1 := by simp
  rw [isLineSpread_pgThreeTwoSpread.natCard_filter_le_hyperplane hH hfin (by omega)]
  simp

end ConcreteWitness

end Projectivization
