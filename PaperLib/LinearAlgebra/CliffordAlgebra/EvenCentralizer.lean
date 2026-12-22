module

public import PaperLib.LinearAlgebra.CliffordAlgebra.CasimirArf
public import Mathlib.Algebra.Central.Defs

import PaperLib.LinearAlgebra.CliffordAlgebra.ArfDickson
import PaperLib.LinearAlgebra.QuadraticForm.DicksonInvariant
import Mathlib.Algebra.Central.Basic
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Basic

/-!
# Centralizers of Even Clifford Subalgebras and Characteristic-2 Full Centers

This module establishes three foundational structural results for nondegenerate Clifford algebras
across all characteristics:

1. **Symplectic polar coordinate normal form and existence in characteristic `2`**:
   A quadratic form `Q` on a module with symplectic polar basis `b` expands as
   `Q(x) = ∑ x_i y_i + ∑ (x_i^2 Q(e_i) + y_i^2 Q(f_i))`, and conversely in characteristic `2` this
   coordinate identity characterizes symplectic polar frames together with the diagonal values
   `Q(b j)`. Over a field `K` of characteristic `2`, any finite-dimensional quadratic space whose
   polar bilinear form `Q.polarBilin` is nondegenerate admits a symplectic polar basis and has even
   dimension.
2. **Centralizer of `even Q` in characteristic `≠ 2`**:
   For an anisotropic orthogonal basis `b : Fin n → V` over a field `K` with invertible `2` and
   volume element `ω = ((List.ofFn b).map (ι Q)).prod`, the centralizer of `even Q` in
   `CliffordAlgebra Q` is `K ⊕ K · ω = Algebra.adjoin K {ω}` for every `n : ℕ` (including `n = 0`),
   of dimension `2` whenever `0 < n`.
3. **Centralizer of `even Q` and full centrality in characteristic `2`**:
   Over any commutative ring `R` of characteristic `2` with a symplectic polar basis `b` of
   half-rank `m : ℕ` (including `m = 0`), every element of `CliffordAlgebra Q` commuting with
   `even Q` already lies in `even Q`, giving
   `Subalgebra.centralizer R (even Q : Set (CliffordAlgebra Q)) = Algebra.adjoin R {casimirArf}`
   (and `Subalgebra.center R (even Q) = Algebra.adjoin R {casimirArf}` for all `m : ℕ`), and
   forcing `CliffordAlgebra Q` to be central over `R`. Over a field `K` of characteristic `2`,
   nondegeneracy of `Q.polarBilin` on a finite-dimensional space implies
   `Algebra.IsCentral K (CliffordAlgebra Q)`.

## Main declarations

* `QuadraticForm.IsSymplecticPolarFrame.eq_sum_charTwo`,
  `QuadraticForm.IsSymplecticPolarFrame.of_eq_sum_charTwo`: coordinate expansion of a quadratic form
  in a symplectic polar basis and its characteristic-`2` converse.
* `QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate`,
  `QuadraticForm.even_finrank_of_polarBilin_nondegenerate`: existence of symplectic polar bases and
  even dimension for finite-dimensional characteristic-`2` quadratic spaces with nondegenerate
  polar bilinear form.
* `CliffordAlgebra.mem_centralizer_even_iff_exists_eq_add_smul_volume`,
  `CliffordAlgebra.centralizer_even_eq_adjoin_volume`,
  `CliffordAlgebra.finrank_centralizer_even_eq_two`: centralizer of `even Q` in `CliffordAlgebra Q`
  with invertible `2` for all `n : ℕ`.
* `CliffordAlgebra.mem_centralizer_even_iff_exists_eq_add_smul_casimirArf`,
  `CliffordAlgebra.centralizer_even_eq_adjoin_casimirArf`,
  `CliffordAlgebra.center_even_eq_adjoin_casimirArf'`,
  `CliffordAlgebra.finrank_centralizer_even_charTwo`,
  `CliffordAlgebra.isCentral_of_hasSymplecticPolarFrame`,
  `CliffordAlgebra.isCentral_of_polarBilin_nondegenerate`: characteristic-`2` centralizer of
  `even Q` and full centrality of `CliffordAlgebra Q`.
-/

public section

/-! ### 1. Characteristic-2 nondegeneracy and symplectic polar bases -/

namespace QuadraticForm

section SymplecticCoordinateForm

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma map_sum_ortho_fin (Q : QuadraticForm R M) {k : ℕ} (v : Fin k → M)
    (ho : ∀ i j, i ≠ j → QuadraticMap.polar Q (v i) (v j) = 0) :
    Q (∑ i, v i) = ∑ i, Q (v i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, QuadraticMap.map_add ⇑Q, Fin.sum_univ_castSucc]
    have hp : QuadraticMap.polar Q (∑ i : Fin k, v i.castSucc) (v (Fin.last k)) = 0 := by
      rw [← QuadraticMap.polarBilin_apply_apply, map_sum, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun i _ ↦ ho i.castSucc (Fin.last k) (Fin.castSucc_ne_last i)
    rw [hp, add_zero, ih (fun i ↦ v i.castSucc) fun i j hij ↦
      ho i.castSucc j.castSucc ((Fin.castSucc_injective k).ne hij)]

/-- Coordinate expansion of a quadratic form in a symplectic polar basis `b` over any commutative
ring `R`: `Q x = ∑ i, x_i y_i + ∑ i, (x_i ^ 2 * Q (e i) + y_i ^ 2 * Q (f i))`. -/
theorem IsSymplecticPolarFrame.eq_sum_charTwo {Q : QuadraticForm R M} {m : ℕ}
    {b : Module.Basis (Fin m ⊕ Fin m) R M}
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) (x : M) :
    Q x = ∑ i : Fin m, (b.repr x (.inl i) * b.repr x (.inr i)) +
      ∑ i : Fin m, (b.repr x (.inl i) ^ 2 * Q (b (.inl i)) +
        b.repr x (.inr i) ^ 2 * Q (b (.inr i))) := by
  let c := b.repr x
  let p : Fin m → M := fun i ↦ c (.inl i) • b (.inl i) + c (.inr i) • b (.inr i)
  have hx : x = ∑ i : Fin m, p i := by
    conv_lhs => rw [← b.sum_repr x]
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have hp_ortho : ∀ i j, i ≠ j → QuadraticMap.polar Q (p i) (p j) = 0 := fun i j hij ↦ by
    have hef : QuadraticMap.polar Q (b (.inl i)) (b (.inr j)) = 0 := by simpa [hij] using hb.1 i j
    have hfe : QuadraticMap.polar Q (b (.inr i)) (b (.inl j)) = 0 := by
      rw [QuadraticMap.polar_comm]
      simpa [Ne.symm hij] using hb.1 j i
    simp [p, QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
      hb.2.1 i j hij, hb.2.2 i j hij, hef, hfe]
  conv_lhs => rw [hx, map_sum_ortho_fin Q p hp_ortho]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [QuadraticMap.map_add ⇑Q, Q.map_smul, Q.map_smul, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, hb.1 i i]
  simp only [↓reduceIte, smul_eq_mul]
  ring

/-- Converse in characteristic `2`: if `Q x = ∑ i, x_i y_i + ∑ j, a j * c_j ^ 2` in coordinates
of a basis `b : Basis (Fin m ⊕ Fin m) R M`, then `b` is a symplectic polar frame for `Q` with
diagonal values `Q (b j) = a j`. -/
theorem IsSymplecticPolarFrame.of_eq_sum_charTwo [CharP R 2] {Q : QuadraticForm R M} {m : ℕ}
    (b : Module.Basis (Fin m ⊕ Fin m) R M) (a : Fin m ⊕ Fin m → R)
    (hQ : ∀ x : M, Q x = ∑ i : Fin m, b.repr x (.inl i) * b.repr x (.inr i) +
      ∑ j : Fin m ⊕ Fin m, a j * b.repr x j ^ 2) :
    Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) ∧
      ∀ j, Q (b j) = a j := by
  have hpolar : ∀ x y : M, QuadraticMap.polar Q x y =
      ∑ i : Fin m, (b.repr x (.inl i) * b.repr y (.inr i) +
        b.repr y (.inl i) * b.repr x (.inr i)) := fun x y ↦ by
    rw [QuadraticMap.polar, hQ (x + y), hQ x, hQ y]
    have hdiag : ∑ j : Fin m ⊕ Fin m, a j * b.repr (x + y) j ^ 2 =
        ∑ j : Fin m ⊕ Fin m, a j * b.repr x j ^ 2 +
          ∑ j : Fin m ⊕ Fin m, a j * b.repr y j ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_add, add_apply, CharTwo.add_sq, mul_add]
    have hcross : ∑ i : Fin m, b.repr (x + y) (.inl i) * b.repr (x + y) (.inr i) =
        ∑ i : Fin m, b.repr x (.inl i) * b.repr x (.inr i) +
          ∑ i : Fin m, b.repr y (.inl i) * b.repr y (.inr i) +
          ∑ i : Fin m, (b.repr x (.inl i) * b.repr y (.inr i) +
            b.repr y (.inl i) * b.repr x (.inr i)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [map_add, add_apply]
      ring
    rw [hdiag, hcross]
    ring
  refine ⟨⟨fun i j ↦ ?_, fun i j _ ↦ ?_, fun i j _ ↦ ?_⟩, fun j ↦ ?_⟩
  · rw [hpolar]
    simp only [Module.Basis.repr_self, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
      Sum.inl.injEq, Sum.inr.injEq, mul_zero, add_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [hpolar]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [Module.Basis.repr_self, Finsupp.single_apply]
  · rw [hpolar]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [Module.Basis.repr_self, Finsupp.single_apply]
  · rw [hQ (b j)]
    have hfirst : ∑ i : Fin m, b.repr (b j) (.inl i) * b.repr (b j) (.inr i) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      cases j <;> simp [Module.Basis.repr_self, Finsupp.single_apply]
    rw [hfirst, zero_add, Finset.sum_eq_single j]
    · simp [Module.Basis.repr_self]
    · intro k _ hkj
      simp [Module.Basis.repr_self, hkj.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj

end SymplecticCoordinateForm

section CharTwoNondegenerate

variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]

/-- Over a field `K` of characteristic `2`, every quadratic form `Q` on a finite-dimensional
vector space whose polar bilinear form `Q.polarBilin` is nondegenerate admits a symplectic polar
basis. -/
theorem hasSymplecticPolarBasis_of_polarBilin_nondegenerate [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hnd : Q.polarBilin.Nondegenerate) :
    Q.HasSymplecticPolarBasis := by
  obtain ⟨m, b, hb⟩ :=
    LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J (isAlt_polarBilin Q) hnd
  have hmat : ∀ u v, QuadraticMap.polar Q (b u) (b v) = Matrix.J (Fin m) K u v := fun u v ↦ by
    simpa [LinearMap.BilinForm.toMatrix_apply] using congrFun (congrFun hb u) v
  refine ⟨m, b, fun i j ↦ ?_, fun i j _ ↦ ?_, fun i j _ ↦ ?_⟩
  · rw [hmat, Matrix.J, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, CharTwo.neg_eq]
  · rw [hmat, Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
  · rw [hmat, Matrix.J, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]

end CharTwoNondegenerate

end QuadraticForm

/-! ### 2. Centralizer of `even Q` in characteristic `≠ 2` -/

namespace CliffordAlgebra

private lemma finrank_subalgebra_eq_two {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {S : Subalgebra K A} {w : A} (hw : w ∈ S) (hind : LinearIndependent K ![(1 : A), w])
    (hspan : ∀ x ∈ S, ∃ a c : K, x = algebraMap K A a + c • w) :
    Module.finrank K S = 2 := by
  let v : Fin 2 → S := ![1, ⟨w, hw⟩]
  have hv_ind : LinearIndependent K v := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    have hg' := congrArg Subtype.val hg
    simp only [Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_one, ZeroMemClass.coe_zero] at hg'
    exact Fintype.linearIndependent_iff.mp hind g (by simpa [Fin.sum_univ_two] using hg')
  have hv_span : ⊤ ≤ Submodule.span K (Set.range v) := by
    rintro ⟨x, hx⟩ -
    obtain ⟨a, c, rfl⟩ := hspan x hx
    have hx_eq : (⟨algebraMap K A a + c • w, hx⟩ : S) = a • v 0 + c • v 1 :=
      Subtype.ext (by simp [v, Algebra.algebraMap_eq_smul_one])
    rw [hx_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  exact (Module.finrank_eq_card_basis (Module.Basis.mk hv_ind hv_span)).trans (Fintype.card_fin 2)

section CharNeTwoEvenCentralizer

variable {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} {n : ℕ}

private lemma basis_univ_eq_prod_ofFn (b : Module.Basis (Fin n) K V)
    (hb : (QuadraticMap.associated Q).IsOrthoᵢ b) :
    basis Q b Finset.univ = ((List.ofFn b).map (ι Q)).prod := by
  rw [basis_eq_prod_map_sort hb]
  have hsort : (Finset.univ : Finset (Fin n)).sort = List.finRange n := by
    rw [← List.toFinset_finRange]
    exact (List.toFinset_sort (· ≤ ·) (List.nodup_finRange n)).mpr
      ((List.sortedLT_finRange n).pairwise.imp le_of_lt)
  rw [hsort, List.ofFn_eq_map]

private lemma volume_mem_centralizer_even (b : Module.Basis (Fin n) K V)
    (hb : (QuadraticMap.associated Q).IsOrthoᵢ b) :
    ((List.ofFn b).map (ι Q)).prod ∈
      Subalgebra.centralizer K (even Q : Set (CliffordAlgebra Q)) := by
  set ω : CliffordAlgebra Q := ((List.ofFn b).map (ι Q)).prod
  have hl : (List.ofFn b).Pairwise Q.IsOrtho :=
    List.pairwise_ofFn.mpr fun _ _ hij ↦ QuadraticMap.associated_isOrtho.mp (hb (Fin.ne_of_lt hij))
  have hspan : Submodule.span K {x : V | x ∈ List.ofFn b} = ⊤ := by
    have hset : {x : V | x ∈ List.ofFn b} = Set.range b := by ext x; simp
    rw [hset, b.span_eq]
  have hvec : ∀ v : V, ω * ι Q v = ((-1 : K) ^ (n - 1)) • (ι Q v * ω) := by
    intro v
    rcases Nat.even_or_odd n with hev | hodd
    · rcases n with _ | k
      · have hv : v = 0 := by
          rw [← b.sum_repr v]
          simp
        simp [hv]
      · have hlen : Even (List.ofFn b).length := by simpa using hev
        have hodd' : Odd (k + 1 - 1) := by
          simpa using Nat.Even.sub_odd (Nat.succ_pos k) hev odd_one
        rw [hodd'.neg_one_pow, neg_one_smul]
        exact prod_map_ι_mul_ι_of_even_length hl hlen (hspan.ge Submodule.mem_top)
    · have hlen : Odd (List.ofFn b).length := by simpa using hodd
      have hev' : Even (n - 1) := Nat.Odd.sub_odd hodd odd_one
      rw [hev'.neg_one_pow, one_smul]
      exact prod_map_ι_mul_ι_of_odd_length hl hlen (hspan.ge Submodule.mem_top)
  have hcomm_even : ∀ y : CliffordAlgebra Q, y ∈ evenOdd Q 0 → y * ω = ω * y := fun y hy ↦ by
    induction y, hy using even_induction with
    | algebraMap r => exact Algebra.commutes r ω
    | add x₁ x₂ _ _ hx₁ hx₂ => rw [add_mul, mul_add, hx₁, hx₂]
    | ι_mul_ι_mul m₁ m₂ x _ ih =>
      have hsq : ((-1 : K) ^ (n - 1)) * ((-1 : K) ^ (n - 1)) = 1 := by simp [← mul_pow]
      have hpair : ι Q m₁ * ι Q m₂ * ω = ω * (ι Q m₁ * ι Q m₂) := by
        calc ι Q m₁ * ι Q m₂ * ω
            = (((-1 : K) ^ (n - 1)) * ((-1 : K) ^ (n - 1))) • (ι Q m₁ * (ι Q m₂ * ω)) := by
              rw [hsq, one_smul, mul_assoc]
          _ = ((-1 : K) ^ (n - 1)) • (ι Q m₁ * (ω * ι Q m₂)) := by
              rw [mul_smul, ← mul_smul_comm, ← hvec m₂]
          _ = ((-1 : K) ^ (n - 1)) • (ι Q m₁ * ω) * ι Q m₂ := by
              rw [← mul_assoc, smul_mul_assoc]
          _ = ω * (ι Q m₁ * ι Q m₂) := by rw [← hvec m₁, mul_assoc]
      calc ι Q m₁ * ι Q m₂ * x * ω
          = ι Q m₁ * ι Q m₂ * (x * ω) := by rw [mul_assoc]
        _ = ι Q m₁ * ι Q m₂ * (ω * x) := by rw [ih]
        _ = (ι Q m₁ * ι Q m₂ * ω) * x := by simp only [mul_assoc]
        _ = ω * (ι Q m₁ * ι Q m₂ * x) := by rw [hpair]; simp only [mul_assoc]
  rw [Subalgebra.mem_centralizer_iff]
  intro y hy
  exact hcomm_even y (by rwa [← even_toSubmodule, Subalgebra.mem_toSubmodule])

/-- Over a field `K` with invertible `2`, for any anisotropic orthogonal basis
`b : Basis (Fin n) K V` (for every `n : ℕ`, including `n = 0`), an element of `CliffordAlgebra Q`
centralizes `even Q` if and only if it has the form `a · 1 + c • ω`, where
`ω = ((List.ofFn b).map (ι Q)).prod`. -/
theorem mem_centralizer_even_iff_exists_eq_add_smul_volume
    (b : Module.Basis (Fin n) K V) (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    (hQ : ∀ i, Q (b i) ≠ 0) {x : CliffordAlgebra Q} :
    x ∈ Subalgebra.centralizer K (even Q : Set (CliffordAlgebra Q)) ↔
      ∃ a c : K, x = algebraMap K (CliffordAlgebra Q) a + c • ((List.ofFn b).map (ι Q)).prod := by
  set ω : CliffordAlgebra Q := ((List.ofFn b).map (ι Q)).prod
  refine ⟨fun hx ↦ ?_, ?_⟩
  · let B := basis Q b
    have hcoord_zero : ∀ s : Finset (Fin n), s ≠ ∅ → s ≠ Finset.univ → B.repr x s = 0 := by
      intro s hs_ne hs_univ
      obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hs_ne
      obtain ⟨j, hj⟩ : ∃ j : Fin n, j ∉ s := by
        by_contra! hall
        exact hs_univ (Finset.eq_univ_of_forall hall)
      have hu_unit : IsUnit (ι Q (b i) * ι Q (b j)) := by
        simpa using isUnit_prod_map_ι (Q := Q) (l := [b i, b j]) (by
          simpa using (isUnit_iff_ne_zero.mpr (hQ i)).mul (isUnit_iff_ne_zero.mpr (hQ j)))
      obtain ⟨U, hU⟩ := hu_unit
      have hU_even : (U : CliffordAlgebra Q) ∈ (even Q : Set (CliffordAlgebra Q)) := by
        change (U : CliffordAlgebra Q) ∈ even Q
        rw [← Subalgebra.mem_toSubmodule, even_toSubmodule, hU]
        simpa only [(by decide : (1 : ZMod 2) + 1 = 0)] using
          SetLike.mul_mem_graded (ι_mem_evenOdd_one Q (b i)) (ι_mem_evenOdd_one Q (b j))
      have hcommU : (U : CliffordAlgebra Q) * x = x * (U : CliffordAlgebra Q) :=
        (Subalgebra.mem_centralizer_iff K).mp hx U hU_even
      let conjU : CliffordAlgebra Q →ₗ[K] CliffordAlgebra Q :=
        (LinearMap.mulLeft K (↑U⁻¹ : CliffordAlgebra Q)).comp
          (LinearMap.mulRight K (U : CliffordAlgebra Q))
      have hconj_x : conjU x = x := by
        change (↑U⁻¹ : CliffordAlgebra Q) * (x * U) = x
        rw [← hcommU, ← mul_assoc, Units.inv_mul, one_mul]
      have hconj_B : ∀ t : Finset (Fin n),
          conjU (B t) = (if i ∈ t ↔ j ∈ t then (1 : K) else -1) • B t := by
        intro t
        have hstep : ∀ k : Fin n, B t * ι Q (b k) =
            (if k ∈ t then (-1 : K) ^ (t.card - 1) else (-1 : K) ^ t.card) •
              (ι Q (b k) * B t) := fun k ↦ by
          by_cases hk : k ∈ t
          · rw [ite_eq_left hk]; exact basis_mul_ι_of_mem hb hk
          · rw [ite_eq_right hk]; exact basis_mul_ι_of_notMem hb hk
        have hBU : B t * (U : CliffordAlgebra Q) =
            ((if i ∈ t then (-1 : K) ^ (t.card - 1) else (-1 : K) ^ t.card) *
              (if j ∈ t then (-1 : K) ^ (t.card - 1) else (-1 : K) ^ t.card)) •
              ((U : CliffordAlgebra Q) * B t) := by
          rw [hU, ← mul_assoc, hstep i, smul_mul_assoc, mul_assoc, hstep j, mul_smul_comm,
            smul_smul, mul_assoc]
        have hsign : (if i ∈ t then (-1 : K) ^ (t.card - 1) else (-1 : K) ^ t.card) *
            (if j ∈ t then (-1 : K) ^ (t.card - 1) else (-1 : K) ^ t.card) =
            if i ∈ t ↔ j ∈ t then (1 : K) else -1 := by
          by_cases hit : i ∈ t <;> by_cases hjt : j ∈ t
          · simp [hit, hjt, ← mul_pow]
          · have hpos : 1 ≤ t.card := Finset.one_le_card.mpr ⟨i, hit⟩
            simp only [hit, hjt, ↓reduceIte, iff_false, not_true_eq_false]
            rw [← pow_add, show t.card - 1 + t.card = 2 * (t.card - 1) + 1 by omega, pow_succ,
              pow_mul]
            norm_num
          · have hpos : 1 ≤ t.card := Finset.one_le_card.mpr ⟨j, hjt⟩
            simp only [hit, hjt, ↓reduceIte, false_iff, not_true_eq_false]
            rw [← pow_add, show t.card + (t.card - 1) = 2 * (t.card - 1) + 1 by omega, pow_succ,
              pow_mul]
            norm_num
          · simp [hit, hjt, ← mul_pow]
        change (↑U⁻¹ : CliffordAlgebra Q) * (B t * U) = _
        rw [hBU, hsign, mul_smul_comm, ← mul_assoc, Units.inv_mul, one_mul]
      have hc := congrArg (B.coord s) hconj_x
      conv_lhs at hc => rw [← B.sum_repr x]
      rw [map_sum, map_sum, Finset.sum_eq_single s] at hc
      · rw [map_smul, hconj_B s, ite_eq_right (by simp [hi, hj]), map_smul, map_smul,
          Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
          smul_eq_mul, smul_eq_mul, mul_one, mul_neg_one, Module.Basis.coord_apply] at hc
        have h2 : (2 : K) * B.repr x s = 0 := by
          have : B.repr x s + B.repr x s = 0 := by
            simpa [neg_eq_iff_add_eq_zero] using hc
          rwa [← two_mul] at this
        exact (mul_eq_zero.mp h2).resolve_left (isUnit_of_invertible (2 : K)).ne_zero
      · intro t _ hts
        rw [map_smul, hconj_B t, map_smul, map_smul, Module.Basis.coord_apply,
          Module.Basis.repr_self, Finsupp.single_eq_of_ne hts.symm, smul_zero, smul_zero]
      · intro hs_mem
        exact absurd (Finset.mem_univ s) hs_mem
    have hω_eq : B Finset.univ = ω := basis_univ_eq_prod_ofFn b hb
    by_cases h0 : (∅ : Finset (Fin n)) = Finset.univ
    · refine ⟨B.repr x ∅, 0, ?_⟩
      rw [zero_smul, add_zero]
      conv_lhs => rw [← B.sum_repr x]
      rw [Finset.sum_eq_single ∅]
      · rw [Algebra.algebraMap_eq_smul_one, ← basis_empty (Q := Q) b]
      · intro s _ hs
        exact absurd (Finset.subset_empty.mp (h0 ▸ Finset.subset_univ s)) hs
      · intro hem
        exact absurd (Finset.mem_univ ∅) hem
    · refine ⟨B.repr x ∅, B.repr x Finset.univ, ?_⟩
      conv_lhs => rw [← B.sum_repr x]
      rw [← Finset.sum_subset (Finset.subset_univ ({∅, Finset.univ} : Finset (Finset (Fin n))))]
      · rw [Finset.sum_pair h0, ← hω_eq, Algebra.algebraMap_eq_smul_one, ← basis_empty (Q := Q) b]
      · intro s _ hs
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        rw [hcoord_zero s hs.1 hs.2, zero_smul]
  · rintro ⟨a, c, rfl⟩
    exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ a)
      (Subalgebra.smul_mem _ (volume_mem_centralizer_even b hb) c)

/-- Over a field `K` with invertible `2`, for any anisotropic orthogonal basis
`b : Basis (Fin n) K V` (for every `n : ℕ`, including `n = 0`), the centralizer of `even Q` in
`CliffordAlgebra Q` equals `Algebra.adjoin K {((List.ofFn b).map (ι Q)).prod}`. -/
theorem centralizer_even_eq_adjoin_volume
    (b : Module.Basis (Fin n) K V) (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    (hQ : ∀ i, Q (b i) ≠ 0) :
    Subalgebra.centralizer K (even Q : Set (CliffordAlgebra Q)) =
      Algebra.adjoin K {((List.ofFn b).map (ι Q)).prod} := by
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨a, c, rfl⟩ := (mem_centralizer_even_iff_exists_eq_add_smul_volume b hb hQ).mp hx
    exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ a)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) c)
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (volume_mem_centralizer_even b hb))

/-- Over a field `K` with invertible `2`, for any anisotropic orthogonal basis
`b : Basis (Fin n) K V` with `0 < n`, the centralizer of `even Q` in `CliffordAlgebra Q` has
dimension `2`. -/
theorem finrank_centralizer_even_eq_two (hn : 0 < n)
    (b : Module.Basis (Fin n) K V) (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    (hQ : ∀ i, Q (b i) ≠ 0) :
    Module.finrank K (Subalgebra.centralizer K (even Q : Set (CliffordAlgebra Q))) = 2 := by
  have hne : (∅ : Finset (Fin n)) ≠ Finset.univ := fun h ↦
    Finset.notMem_empty ⟨0, hn⟩ (h ▸ Finset.mem_univ _)
  refine finrank_subalgebra_eq_two (volume_mem_centralizer_even b hb)
    (Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_)
    fun x hx ↦ (mem_centralizer_even_iff_exists_eq_add_smul_volume b hb hQ).mp hx
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hg
  rw [← basis_empty (Q := Q) b, ← basis_univ_eq_prod_ofFn b hb] at hg
  have hc0 := congrArg ((basis Q b).coord ∅) hg
  have hc1 := congrArg ((basis Q b).coord Finset.univ) hg
  simp only [map_add, map_smul, map_zero, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, hne, hne.symm, ↓reduceIte, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add] at hc0 hc1
  intro i; fin_cases i
  · exact hc0
  · exact hc1

end CharNeTwoEvenCentralizer

/-! ### 3. Centralizer of `even Q` and full centrality in characteristic `2` -/

section CharTwoEvenCentralizer

variable {R M : Type*} [CommRing R] [CharP R 2] [AddCommGroup M] [Module R M]
  {Q : QuadraticForm R M} {m : ℕ}

private lemma char2_sub_eq_add {A : Type*} [Ring A] [Algebra R A] (x y : A) : x - y = x + y := by
  have h2 : (2 : A) = 0 := by
    rw [← map_ofNat (algebraMap R A) 2, CharTwo.two_eq_zero, map_zero]
  have hneg : -y = y := neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, h2, zero_mul])
  rw [sub_eq_add_neg, hneg]

private lemma commutator_list_prod {α A : Type*} [DecidableEq α] [Ring A]
    (u : A) (f : α → A) (k : α) (hcomm : ∀ i, i ≠ k → u * f i = f i * u) :
    ∀ {l : List α}, l.Nodup → k ∈ l →
      u * (l.map f).prod - (l.map f).prod * u =
        (l.map fun i ↦ if i = k then u * f k - f k * u else f i).prod
  | [], _, h => nomatch h
  | a :: t, hnod, hmem => by
    obtain ⟨ha_not, ht_nod⟩ := List.nodup_cons.mp hnod
    simp only [List.map_cons, List.prod_cons]
    by_cases hak : a = k
    · subst hak
      have hu_t : (t.map f).prod * u = u * (t.map f).prod :=
        (Commute.list_prod_left _ _ fun x hx ↦ by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
          exact (hcomm i fun h ↦ ha_not (h ▸ hi)).symm).eq
      have ht : (t.map fun i ↦ if i = a then u * f a - f a * u else f i) = t.map f :=
        List.map_congr_left fun i hi ↦ ite_eq_right fun (h : i = a) ↦ ha_not (h ▸ hi)
      rw [ite_eq_left rfl, ht, mul_assoc (f a), hu_t, ← mul_assoc, ← mul_assoc, ← sub_mul]
    · have hk_t := (List.mem_cons.mp hmem).resolve_left (Ne.symm hak)
      rw [ite_eq_right hak, ← mul_assoc, hcomm a hak, mul_assoc, mul_assoc, ← mul_sub,
        commutator_list_prod u f k hcomm ht_nod hk_t]

private lemma mem_even_of_mem_centralizer_even
    (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)))
    {x : CliffordAlgebra Q}
    (hx : x ∈ Subalgebra.centralizer R (even Q : Set (CliffordAlgebra Q))) :
    x ∈ even Q := by
  let B_basis := symplecticOrderedBasis b hb
  have had_basis : ∀ (k : Fin m) (s : Finset (Fin m ×ₗ Bool)),
      let zk := (planeCasimir Q (fun j ↦ b (.inl j)) (fun j ↦ b (.inr j)) k : CliffordAlgebra Q)
      zk * B_basis s - B_basis s * zk =
        if (decide (toLex (k, false) ∈ s)) != (decide (toLex (k, true) ∈ s)) then B_basis s
        else 0 := by
    intro k s zk
    rw [symplecticOrderedBasis_eq_prod_planeFactor b hb]
    have hcomm : ∀ i, i ≠ k →
        zk * symplecticPlaneFactor Q b s i = symplecticPlaneFactor Q b s i * zk := by
      intro i hik
      rw [symplecticPlaneFactor_def]
      refine (Commute.mul_right ?_ ?_).eq
      · split_ifs
        · exact planeCasimir_commute_ι_of_polar_eq_zero (hb.2.1 k i hik.symm)
            (by rw [QuadraticMap.polar_comm]; simpa [hik] using hb.1 i k)
        · exact Commute.one_right _
      · split_ifs
        · exact planeCasimir_commute_ι_of_polar_eq_zero (by simpa [hik.symm] using hb.1 k i)
            (hb.2.2 k i hik.symm)
        · exact Commute.one_right _
    rw [commutator_list_prod zk _ k hcomm (List.nodup_finRange m) (List.mem_finRange k)]
    have hkk : QuadraticMap.polar Q (b (.inl k)) (b (.inr k)) = 1 := by simpa using hb.1 k k
    have hzero : zk * symplecticPlaneFactor Q b s k - symplecticPlaneFactor Q b s k * zk = 0 →
        ((List.finRange m).map fun i ↦ if i = k then
          zk * symplecticPlaneFactor Q b s k - symplecticPlaneFactor Q b s k * zk
          else symplecticPlaneFactor Q b s i).prod = 0 := fun h0 ↦
      List.prod_eq_zero (List.mem_map.mpr ⟨k, List.mem_finRange k, by simp [h0]⟩)
    have hself : zk * symplecticPlaneFactor Q b s k - symplecticPlaneFactor Q b s k * zk =
        symplecticPlaneFactor Q b s k →
        ((List.finRange m).map fun i ↦ if i = k then
          zk * symplecticPlaneFactor Q b s k - symplecticPlaneFactor Q b s k * zk
          else symplecticPlaneFactor Q b s i).prod =
          ((List.finRange m).map (symplecticPlaneFactor Q b s)).prod := fun hs ↦ by
      congr 1; refine List.map_congr_left fun i _ ↦ ?_
      by_cases hik : i = k <;> simp [hik, hs]
    by_cases h1 : toLex (k, false) ∈ s <;> by_cases h2 : toLex (k, true) ∈ s
    · simp only [h1, h2, decide_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact hzero (by simp [symplecticPlaneFactor_def, h1, h2, zk])
    · simp only [h1, h2, decide_true, decide_false, Bool.bne_false, ↓reduceIte]
      refine hself ?_
      simp only [symplecticPlaneFactor_def, h1, h2, ↓reduceIte, mul_one]
      rw [planeCasimir_mul_ι_left hkk, mul_sub, mul_one, char2_sub_eq_add (R := R)]
      exact sub_add_cancel _ _
    · simp only [h1, h2, decide_false, decide_true, Bool.bne_true, Bool.not_false, ↓reduceIte]
      refine hself ?_
      simp only [symplecticPlaneFactor_def, h1, h2, ↓reduceIte, one_mul]
      rw [planeCasimir_mul_ι_right hkk, mul_sub, mul_one, char2_sub_eq_add (R := R)]
      exact sub_add_cancel _ _
    · simp only [h1, h2, decide_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact hzero (by simp [symplecticPlaneFactor_def, h1, h2])
  have hvanish : ∀ s : Finset (Fin m ×ₗ Bool),
      (∃ k : Fin m, ((decide (toLex (k, false) ∈ s)) != (decide (toLex (k, true) ∈ s))) = true) →
        B_basis.repr x s = 0 := by
    rintro s ⟨k, hks⟩
    let zk := planeCasimir Q (fun j ↦ b (.inl j)) (fun j ↦ b (.inr j)) k
    let ad_k : CliffordAlgebra Q →ₗ[R] CliffordAlgebra Q :=
      LinearMap.mulLeft R (zk : CliffordAlgebra Q) - LinearMap.mulRight R (zk : CliffordAlgebra Q)
    have had_k_apply : ∀ t, ad_k (B_basis t) =
        if (decide (toLex (k, false) ∈ t)) != (decide (toLex (k, true) ∈ t)) then B_basis t
        else 0 := fun t ↦ had_basis k t
    have had_x : ad_k x = 0 := by
      change (zk : CliffordAlgebra Q) * x - x * zk = 0
      rw [(Subalgebra.mem_centralizer_iff R).mp hx (zk : CliffordAlgebra Q) zk.property, sub_self]
    have hcoord := congrArg (B_basis.coord s) had_x
    conv_lhs at hcoord => rw [← B_basis.sum_repr x]
    rw [map_sum, map_sum, map_zero, Finset.sum_eq_single s] at hcoord
    · rw [map_smul, had_k_apply s, ite_eq_left hks] at hcoord
      dsimp only [B_basis] at hcoord
      simpa [Module.Basis.coord_apply] using hcoord
    · intro t _ hts
      rw [map_smul, had_k_apply t]
      split_ifs
      · dsimp only [B_basis]; simp [Module.Basis.coord_apply, hts]
      · simp
    · intro hs_univ; exact absurd (Finset.mem_univ s) hs_univ
  have hx_eq : x = ((∑ I : Finset (Fin m),
      B_basis.repr x (symplecticPairFinset I) •
        planeCasimirMonomial Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) I : even Q) :
      CliffordAlgebra Q) := by
    change x = (even Q).val _
    rw [map_sum]
    conv_lhs => rw [← B_basis.sum_repr x]
    simp_rw [show ∀ I : Finset (Fin m),
        (even Q).val (B_basis.repr x (symplecticPairFinset I) •
          planeCasimirMonomial Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) I) =
        B_basis.repr x (symplecticPairFinset I) • B_basis (symplecticPairFinset I) from fun I ↦ by
      rw [map_smul, Subalgebra.coe_val, coe_planeCasimirMonomial_eq_symplecticOrderedBasis b hb I]]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image symplecticPairFinset)),
      Finset.sum_image (fun _ _ _ _ h ↦ symplecticPairFinset_injective h)]
    intro s _ hs_not
    have hex : ∃ k : Fin m,
        ((decide (toLex (k, false) ∈ s)) != (decide (toLex (k, true) ∈ s))) = true := by
      by_contra hno
      refine hs_not (Finset.mem_image.mpr ⟨Finset.univ.filter (fun k ↦ toLex (k, false) ∈ s),
        Finset.mem_univ _, Finset.ext fun p ↦ ?_⟩)
      rw [mem_symplecticPairFinset, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      rcases hp : ofLex p with ⟨k, false | true⟩
      · have hp0 : p = toLex (k, false) := by rw [← toLex_ofLex p, hp]
        rw [hp0]
      · have hp0 : p = toLex (k, true) := by rw [← toLex_ofLex p, hp]
        rw [hp0]
        have hk := not_exists.mp hno k
        by_cases h1 : toLex (k, false) ∈ s <;> by_cases h2 : toLex (k, true) ∈ s <;> simp_all
    rw [hvanish s hex, zero_smul]
  rw [hx_eq]
  exact SetLike.coe_mem _

omit [CharP R 2] in
private lemma casimirArf_mem_centralizer_even
    (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) :
    (casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) : CliffordAlgebra Q) ∈
      Subalgebra.centralizer R (even Q : Set (CliffordAlgebra Q)) := by
  rw [Subalgebra.mem_centralizer_iff]
  intro y hy
  have hc := Subalgebra.mem_center_iff.mp (casimirArf_mem_center b hb) ⟨y, hy⟩
  exact congrArg Subtype.val hc

/-- Over any commutative ring `R` of characteristic `2`, for a symplectic polar basis `b` of any
half-rank `m : ℕ` (including `m = 0`), `Subalgebra.center R (even Q)` equals
`Algebra.adjoin R {casimirArf}`. -/
theorem center_even_eq_adjoin_casimirArf'
    (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) :
    Subalgebra.center R (even Q) =
      Algebra.adjoin R
        ({casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))} : Set (even Q)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine le_antisymm ?_
      (Algebra.adjoin_le (Set.singleton_subset_iff.mpr (casimirArf_mem_center b hb)))
    intro x _
    let B_basis := symplecticOrderedBasis b hb
    have hx_val : (x : CliffordAlgebra Q) =
        algebraMap R (CliffordAlgebra Q) (B_basis.repr (x : CliffordAlgebra Q) ∅) := by
      conv_lhs => rw [← B_basis.sum_repr (x : CliffordAlgebra Q)]
      rw [Finset.sum_eq_single ∅]
      · rw [Algebra.algebraMap_eq_smul_one, symplecticOrderedBasis_empty]
      · intro s _ hs
        exact absurd (Finset.eq_empty_iff_forall_notMem.mpr fun p _ ↦ Fin.elim0 (ofLex p).1) hs
      · intro hem
        exact absurd (Finset.mem_univ ∅) hem
    have hx_eq : x = algebraMap R (even Q) (B_basis.repr (x : CliffordAlgebra Q) ∅) :=
      Subtype.ext hx_val
    rw [hx_eq]
    exact Subalgebra.algebraMap_mem _ _
  · exact center_even_eq_adjoin_casimirArf_of_charTwo hm b hb

/-- Over any commutative ring `R` of characteristic `2`, for a symplectic polar basis `b` of any
half-rank `m : ℕ` (including `m = 0`), an element of `CliffordAlgebra Q` centralizes `even Q` if
and only if it has the form `a · 1 + c • casimirArf`. -/
theorem mem_centralizer_even_iff_exists_eq_add_smul_casimirArf
    (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)))
    {x : CliffordAlgebra Q} :
    x ∈ Subalgebra.centralizer R (even Q : Set (CliffordAlgebra Q)) ↔
      ∃ a c : R, x = algebraMap R (CliffordAlgebra Q) a +
        c • (casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) : CliffordAlgebra Q) := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hx_even : x ∈ even Q := mem_even_of_mem_centralizer_even b hb hx
    have hx_center : (⟨x, hx_even⟩ : even Q) ∈ Subalgebra.center R (even Q) := by
      rw [Subalgebra.mem_center_iff]
      intro y
      exact Subtype.ext ((Subalgebra.mem_centralizer_iff R).mp hx
          (y : CliffordAlgebra Q) y.property)
    rw [center_even_eq_adjoin_casimirArf' b hb] at hx_center
    obtain ⟨a, c, hac⟩ := adjoin_singleton_quadratic_mem (casimirArf_sq_sub_self hb) hx_center
    exact ⟨a, c, by simpa using congrArg Subtype.val hac⟩
  · rintro ⟨a, c, rfl⟩
    exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ a)
      (Subalgebra.smul_mem _ (casimirArf_mem_centralizer_even b hb) c)

/-- Over any commutative ring `R` of characteristic `2`, for a symplectic polar basis `b` of any
half-rank `m : ℕ` (including `m = 0`), the centralizer of `even Q` in `CliffordAlgebra Q` equals
`Algebra.adjoin R {casimirArf}`. -/
theorem centralizer_even_eq_adjoin_casimirArf
    (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) :
    Subalgebra.centralizer R (even Q : Set (CliffordAlgebra Q)) =
      Algebra.adjoin R
        {(casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) : CliffordAlgebra Q)} := by
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨a, c, rfl⟩ := (mem_centralizer_even_iff_exists_eq_add_smul_casimirArf b hb).mp hx
    exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ a)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) c)
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (casimirArf_mem_centralizer_even b hb))

/-- Over any commutative ring `R` of characteristic `2`, the full Clifford algebra
`CliffordAlgebra Q` of any quadratic form admitting a symplectic polar basis of any half-rank
`m : ℕ` (including `m = 0`) is central over `R`. -/
theorem isCentral_of_hasSymplecticPolarFrame
    (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) :
    Algebra.IsCentral R (CliffordAlgebra Q) := by
  refine ⟨fun x hx ↦ ?_⟩
  have hx_cent : x ∈ Subalgebra.centralizer R (even Q : Set (CliffordAlgebra Q)) := by
    rw [Subalgebra.mem_centralizer_iff]
    intro y _
    exact Subalgebra.mem_center_iff.mp hx y
  obtain ⟨a, c, rfl⟩ := (mem_centralizer_even_iff_exists_eq_add_smul_casimirArf b hb).mp hx_cent
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [casimirArf_zero]
  · let _ : Module.Free R M := Module.Free.of_basis b
    let z : CliffordAlgebra Q :=
      (casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) : CliffordAlgebra Q)
    let e₀ : M := b (.inl ⟨0, hm⟩)
    have hcomm : ι Q e₀ * (algebraMap R (CliffordAlgebra Q) a + c • z) =
        (algebraMap R (CliffordAlgebra Q) a + c • z) * ι Q e₀ :=
      Subalgebra.mem_center_iff.mp hx (ι Q e₀)
    have hz_mul : z * ι Q e₀ = ι Q e₀ + ι Q e₀ * z := by
      rw [casimirArf_mul_ι b hb e₀, mul_sub, mul_one, char2_sub_eq_add (R := R)]
    rw [mul_add, add_mul, Algebra.commutes a (ι Q e₀), smul_mul_assoc, mul_smul_comm, hz_mul,
      smul_add] at hcomm
    have hc_ι : ι Q (c • e₀) = 0 := by
      rw [map_smul]
      exact add_right_cancel ((add_left_cancel hcomm).symm.trans (zero_add _).symm)
    have hc_vec : c • e₀ = 0 := ι_injective_of_free Q (hc_ι.trans (map_zero (ι Q)).symm)
    have hc0 : c = 0 := by
      simpa [e₀] using congrArg (b.coord (.inl ⟨0, hm⟩)) hc_vec
    subst hc0
    simp

end CharTwoEvenCentralizer

section CharTwoFieldCentral

variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]

/-- Over a field `K` of characteristic `2`, for a symplectic polar basis `b` of positive half-rank
`0 < m`, the centralizer of `even Q` in `CliffordAlgebra Q` has dimension `2`. -/
theorem finrank_centralizer_even_charTwo {Q : QuadraticForm K V} {m : ℕ} (hm : 0 < m)
    (b : Module.Basis (Fin m ⊕ Fin m) K V)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) :
    Module.finrank K (Subalgebra.centralizer K (even Q : Set (CliffordAlgebra Q))) = 2 :=
  finrank_subalgebra_eq_two (casimirArf_mem_centralizer_even b hb)
    (Fintype.linearIndependent_iff.mpr fun g hg ↦
      Fintype.linearIndependent_iff.mp (linearIndependent_one_casimirArf hm b hb) g <|
        Subtype.ext (by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg ⊢
          simpa using hg))
    fun _ hx ↦ (mem_centralizer_even_iff_exists_eq_add_smul_casimirArf b hb).mp hx

/-- Over a field `K` of characteristic `2`, the Clifford algebra `CliffordAlgebra Q` of any
quadratic form on a finite-dimensional space with nondegenerate polar bilinear form is central
over `K`. -/
theorem isCentral_of_polarBilin_nondegenerate [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hnd : Q.polarBilin.Nondegenerate) :
    Algebra.IsCentral K (CliffordAlgebra Q) := by
  obtain ⟨m, b, hb⟩ := Q.hasSymplecticPolarBasis_of_polarBilin_nondegenerate hnd
  exact isCentral_of_hasSymplecticPolarFrame b hb

end CharTwoFieldCentral

/-! ### 4. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Concrete characteristic-`2` witness on `Fin 2 → ZMod 2`: for `zmod2HyperbolicForm`, the
centralizer of `even Q` has dimension `2` while the full Clifford algebra is central over
`ZMod 2`. -/
theorem zmod2HyperbolicForm_centralizer_and_isCentral :
    Module.finrank (ZMod 2)
        (Subalgebra.centralizer (ZMod 2)
          (even QuadraticForm.zmod2HyperbolicForm :
            Set (CliffordAlgebra QuadraticForm.zmod2HyperbolicForm))) = 2 ∧
      Algebra.IsCentral (ZMod 2) (CliffordAlgebra QuadraticForm.zmod2HyperbolicForm) :=
  ⟨finrank_centralizer_even_charTwo Nat.zero_lt_one QuadraticForm.zmod2Fin2Basis
      QuadraticForm.isSymplecticPolarFrame_zmod2HyperbolicForm,
    isCentral_of_hasSymplecticPolarFrame QuadraticForm.zmod2Fin2Basis
      QuadraticForm.isSymplecticPolarFrame_zmod2HyperbolicForm⟩

/-- Hypothesis-sharpness negative witness in characteristic `2`: for the degenerate zero form on
`Fin 2 → ZMod 2`, `CliffordAlgebra 0` is not central over `ZMod 2`. -/
theorem not_isCentral_zero_zmod2 :
    ¬ Algebra.IsCentral (ZMod 2)
        (CliffordAlgebra (0 : QuadraticForm (ZMod 2) (Fin 2 → ZMod 2))) := by
  intro hcent
  let Q₀ : QuadraticForm (ZMod 2) (Fin 2 → ZMod 2) := 0
  let v : Fin 2 → ZMod 2 := ![1, 0]
  have hv_mem : ι Q₀ v ∈ Subalgebra.center (ZMod 2) (CliffordAlgebra Q₀) := by
    rw [Subalgebra.mem_center_iff]
    intro y
    refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (s := Set.range (ι Q₀))
      ((adjoin_range_ι (Q := Q₀)).ge Algebra.mem_top) ?_).symm.eq
    rintro _ ⟨w, rfl⟩
    have hadd := ι_mul_ι_add_swap (Q := Q₀) v w
    have hpol : QuadraticMap.polar Q₀ v w = 0 := by simp [Q₀, QuadraticMap.polar]
    rw [hpol, map_zero] at hadd
    have h2 : (2 : CliffordAlgebra Q₀) = 0 := by
      have h2z : (2 : ZMod 2) = 0 := by decide
      calc (2 : CliffordAlgebra Q₀)
          = algebraMap (ZMod 2) (CliffordAlgebra Q₀) 2 := (map_ofNat _ 2).symm
        _ = algebraMap (ZMod 2) (CliffordAlgebra Q₀) 0 := congrArg _ h2z
        _ = 0 := map_zero _
    have hneg : -(ι Q₀ w * ι Q₀ v) = ι Q₀ w * ι Q₀ v :=
      neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, h2, zero_mul])
    rw [commute_iff_eq, eq_neg_of_add_eq_zero_left hadd, hneg]
  obtain ⟨a, ha⟩ := (Algebra.IsCentral.mem_center_iff (ZMod 2)).mp hv_mem
  have hv0 : v = 0 := ((ι_eq_algebraMap_iff_of_free v a).mp ha).1
  exact one_ne_zero (congrFun hv0 0)

/-- Concrete characteristic-`≠ 2` witness on `Fin 2 → ℚ`: for the standard sum-of-squares form,
the centralizer of `even Q` in `CliffordAlgebra Q` has dimension `2`. -/
theorem ratSumSquares_finrank_centralizer_even :
    Module.finrank ℚ
      (Subalgebra.centralizer ℚ
        (even (QuadraticMap.weightedSumSquares ℚ (![1, 1] : Fin 2 → ℚ)) :
          Set (CliffordAlgebra
            (QuadraticMap.weightedSumSquares ℚ (![1, 1] : Fin 2 → ℚ))))) = 2 := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let Q : QuadraticForm ℚ (Fin 2 → ℚ) := QuadraticMap.weightedSumSquares ℚ ![1, 1]
  let b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) := Pi.basisFun ℚ (Fin 2)
  have hb : (QuadraticMap.associated Q).IsOrthoᵢ b := by
    intro i j hij
    change QuadraticMap.associated Q (b i) (b j) = 0
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [Q, b, QuadraticMap.associated_apply]
    · simp [Q, b, QuadraticMap.associated_apply]
    · exact absurd rfl hij
  have hQ : ∀ i : Fin 2, Q (b i) ≠ 0 := by
    intro i; fin_cases i <;> simp [Q, b]
  exact finrank_centralizer_even_eq_two Nat.zero_lt_two b hb hQ

end Witnesses

end CliffordAlgebra
