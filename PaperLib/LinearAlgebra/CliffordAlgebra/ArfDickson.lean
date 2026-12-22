module

public import PaperLib.Algebra.CharP.ArtinSchreier
public import PaperLib.LinearAlgebra.CliffordAlgebra.CasimirArf
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Algebra.CharP.Two
import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Conjugation

/-!
# Characteristic-2 Arf Invariant and Dickson Orientation Character

Building on `PaperLib.LinearAlgebra.CliffordAlgebra.CasimirArf`, this module proves parts (2)
and (3) of the main Casimir–Arf–Dickson theorem:

1. **Characteristic-`2` center and Arf invariant**: Over any commutative ring `R` with `2 = 0` and
   symplectic polar basis of positive half-rank `0 < m`, `Subalgebra.center R (even Q)` equals
   `Algebra.adjoin R {casimirArf}` (of dimension `2` over a field `K` of characteristic `2`).
   Quadratic isometries shift `arfScalar` by an Artin–Schreier element in
   `(ExpChar.artinSchreierHom K 2).range`, defining `QuadraticForm.arfInvariant`, additive under
   orthogonal direct sums and separating `zmod2HyperbolicForm` from `zmod2AnisotropicForm` over
   `ZMod 2` despite identical `polarBilin`.
2. **Dickson orientation character**: Over any characteristic-`2` integral domain `R` (such as any
   field `K` of characteristic `2`) and symplectic polar basis (`0 < m`),
   `dicksonHom: orthogonalGroup Q →* Multiplicative (ZMod 2)` sends every reflection to
   `Multiplicative.ofAdd 1` (witnessed over `ZMod 2` by a determinant-`1` reflection).

## Main declarations

* `CliffordAlgebra.center_even_eq_adjoin_casimirArf_of_charTwo`,
  `CliffordAlgebra.center_even_eq_adjoin_casimirArf`, `CliffordAlgebra.finrank_center_even_charTwo`:
  characteristic-`2` center `Z(Cl_0(M, Q)) = K[z]` of dimension `2`.
* `CliffordAlgebra.arfScalar_sub_mem_artinSchreier`, `QuadraticForm.arfInvariant`,
  `QuadraticForm.arfInvariant_eq_of_isometryEquiv`, `QuadraticForm.arfInvariant_prod`,
  `QuadraticForm.not_nonempty_isometryEquiv_zmod2`: intrinsic Arf invariant in `K ⧸ ℘(K)`,
  orthogonal-sum additivity, and `ZMod 2` non-isometry witness.
* `CliffordAlgebra.dicksonHom`,
  `CliffordAlgebra.dicksonHom_reflectionOrthogonal`,
  `CliffordAlgebra.zmod2HyperbolicReflection_det_one_and_dicksonHom`: Dickson scalar equations,
  bundled Dickson homomorphism, and `ZMod 2` determinant-`1` reflection witness.

## References

* Junmin An, Jon-Lark Kim, San Ling, *Embedding linear codes over Z4 into self-orthogonal
  codes*, arXiv:2606.08964 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace CliffordAlgebra

/-! ### 1. Characteristic-2 center and Arf scalar transport -/

section CharTwoCenter

variable {R M : Type*} [CommRing R] [CharP R 2] [AddCommGroup M] [Module R M]
  {Q : QuadraticForm R M} {m : ℕ}

private lemma char2_two_zero {A : Type*} [Ring A] [Algebra R A] : (2 : A) = 0 := by
  rw [← map_ofNat (algebraMap R A) 2, CharTwo.two_eq_zero, map_zero]

private lemma char2_neg_eq {A : Type*} [Ring A] [Algebra R A] (x : A) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, char2_two_zero (R := R), zero_mul])

private lemma char2_sub_eq_add {A : Type*} [Ring A] [Algebra R A] (x y : A) : x - y = x + y := by
  rw [sub_eq_add_neg, char2_neg_eq (R := R)]

private lemma ι_comm_char2 {u v : M} (hp : QuadraticMap.polar Q u v = 0) :
    ι Q u * ι Q v = ι Q v * ι Q u := by
  have h := ι_mul_ι_add_swap (Q := Q) u v; rw [hp, map_zero] at h
  rw [← char2_neg_eq (R := R) (ι Q v * ι Q u)]; exact eq_neg_of_add_eq_zero_left h

private lemma mul_prod_map_at {α A : Type*} [DecidableEq α] [Monoid A]
    (u : A) (f : α → A) (k : α) (hcomm : ∀ i, i ≠ k → u * f i = f i * u) :
    ∀ {l : List α}, l.Nodup → k ∈ l →
      u * (l.map f).prod = (l.map fun i ↦ if i = k then u * f k else f i).prod
  | [], _, h => nomatch h
  | a :: t, hnod, hmem => by
    obtain ⟨ha_not, ht_nod⟩ := List.nodup_cons.mp hnod; simp only [List.map_cons, List.prod_cons]
    by_cases hak : a = k
    · subst hak; rw [ite_eq_left rfl, ← mul_assoc]; congr 1
      exact (List.map_congr_left fun i hi ↦ ite_eq_right fun (h : i = a) ↦ ha_not (h ▸ hi)) ▸ rfl
    · rw [ite_eq_right hak, ← mul_assoc, hcomm a hak, mul_assoc,
        mul_prod_map_at u f k hcomm ht_nod ((List.mem_cons.mp hmem).resolve_left (Ne.symm hak))]

private lemma prod_map_mul_at {α A : Type*} [DecidableEq α] [Monoid A]
    (u : A) (f : α → A) (k : α) (hcomm : ∀ i, i ≠ k → f i * u = u * f i) :
    ∀ {l : List α}, l.Nodup → k ∈ l →
      (l.map f).prod * u = (l.map fun i ↦ if i = k then f k * u else f i).prod
  | [], _, h => nomatch h
  | a :: t, hnod, hmem => by
    obtain ⟨ha_not, ht_nod⟩ := List.nodup_cons.mp hnod; simp only [List.map_cons, List.prod_cons]
    by_cases hak : a = k
    · subst hak
      have hu_t : (t.map f).prod * u = u * (t.map f).prod :=
        (Commute.list_prod_left _ _ fun x hx ↦ by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; exact hcomm i fun h ↦ ha_not (h ▸ hi)).eq
      rw [ite_eq_left rfl, mul_assoc, hu_t, ← mul_assoc]; congr 1
      exact (List.map_congr_left fun i hi ↦ ite_eq_right fun (h : i = a) ↦ ha_not (h ▸ hi)) ▸ rfl
    · rw [ite_eq_right hak, mul_assoc,
        prod_map_mul_at u f k hcomm ht_nod ((List.mem_cons.mp hmem).resolve_left (Ne.symm hak))]

private lemma prod_map_linear_at (S : Type*) [CommRing S] {α A : Type*} [DecidableEq α]
    [Ring A] [Algebra S A] (f : α → A) (k : α) (r s : S) (u v : A) :
    ∀ {l : List α}, l.Nodup → k ∈ l →
      (l.map fun i ↦ if i = k then r • u + s • v else f i).prod =
        r • (l.map fun i ↦ if i = k then u else f i).prod +
          s • (l.map fun i ↦ if i = k then v else f i).prod
  | [], _, h => nomatch h
  | a :: t, hnod, hmem => by
    obtain ⟨ha_not, ht_nod⟩ := List.nodup_cons.mp hnod; simp only [List.map_cons, List.prod_cons]
    by_cases hak : a = k
    · subst hak
      have ht : ∀ w : A, (t.map fun i ↦ if i = a then w else f i) = t.map f :=
        fun w ↦ List.map_congr_left fun i hi ↦ ite_eq_right fun (h : i = a) ↦ ha_not (h ▸ hi)
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ht, ht, ht, add_mul, smul_mul_assoc,
        smul_mul_assoc]
    · have hk_t := (List.mem_cons.mp hmem).resolve_left (Ne.symm hak)
      rw [ite_eq_right hak, ite_eq_right hak, ite_eq_right hak,
        prod_map_linear_at S f k r s u v ht_nod hk_t, mul_add, mul_smul_comm, mul_smul_comm]

private lemma exists_sum_planeCasimirMonomial_of_mem_center
    (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)))
    {x : even Q} (hx : x ∈ Subalgebra.center R (even Q)) :
    ∃ α : Finset (Fin m) → R,
      x = ∑ I : Finset (Fin m),
        α I • planeCasimirMonomial Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) I := by
  let B_basis := symplecticOrderedBasis b hb
  have had_basis : ∀ (k : Fin m) (s : Finset (Fin m ×ₗ Bool)),
      let zk := (planeCasimir Q (fun j ↦ b (.inl j)) (fun j ↦ b (.inr j)) k : CliffordAlgebra Q)
      zk * B_basis s - B_basis s * zk =
        if (decide (toLex (k, false) ∈ s)) != (decide (toLex (k, true) ∈ s)) then B_basis s
        else 0 := by
    intro k s zk; rw [symplecticOrderedBasis_eq_prod_planeFactor b hb]
    have hcomm : ∀ i, i ≠ k →
        zk * symplecticPlaneFactor Q b s i = symplecticPlaneFactor Q b s i * zk := by
      intro i hik; rw [symplecticPlaneFactor_def]; refine (Commute.mul_right ?_ ?_).eq
      · split_ifs
        · exact planeCasimir_commute_ι_of_polar_eq_zero (hb.2.1 k i hik.symm)
            (by rw [QuadraticMap.polar_comm]; simpa [hik] using hb.1 i k)
        · exact Commute.one_right _
      · split_ifs
        · exact planeCasimir_commute_ι_of_polar_eq_zero (by simpa [hik.symm] using hb.1 k i)
            (hb.2.2 k i hik.symm)
        · exact Commute.one_right _
    rw [mul_prod_map_at zk _ k hcomm (List.nodup_finRange m) (List.mem_finRange k),
      prod_map_mul_at zk _ k (fun i hi ↦ (hcomm i hi).symm)
        (List.nodup_finRange m) (List.mem_finRange k)]
    have hkk : QuadraticMap.polar Q (b (.inl k)) (b (.inr k)) = 1 := by simpa using hb.1 k k
    by_cases h1 : toLex (k, false) ∈ s <;> by_cases h2 : toLex (k, true) ∈ s
    · have heq : zk * symplecticPlaneFactor Q b s k = symplecticPlaneFactor Q b s k * zk := by
        simp only [symplecticPlaneFactor_def, h1, h2, ↓reduceIte]; rfl
      simp [h1, h2, heq]
    · have hl : zk * symplecticPlaneFactor Q b s k =
          (1 : R) • (symplecticPlaneFactor Q b s k * zk) +
            (1 : R) • symplecticPlaneFactor Q b s k := by
        simp only [symplecticPlaneFactor_def, h1, h2, ↓reduceIte, mul_one, one_smul]
        rw [planeCasimir_mul_ι_left hkk, mul_sub, mul_one, char2_sub_eq_add (R := R), add_comm]
      have hid : (fun i ↦ if i = k then symplecticPlaneFactor Q b s k
          else symplecticPlaneFactor Q b s i) = symplecticPlaneFactor Q b s := by
        ext i; by_cases hik : i = k <;> simp [hik]
      rw [hl, prod_map_linear_at R _ k 1 1 _ _ (List.nodup_finRange m) (List.mem_finRange k), hid]
      simp [h1, h2]
    · have hl : zk * symplecticPlaneFactor Q b s k =
          (1 : R) • (symplecticPlaneFactor Q b s k * zk) +
            (1 : R) • symplecticPlaneFactor Q b s k := by
        simp only [symplecticPlaneFactor_def, h1, h2, ↓reduceIte, one_mul, one_smul]
        rw [planeCasimir_mul_ι_right hkk, mul_sub, mul_one, char2_sub_eq_add (R := R), add_comm]
      have hid : (fun i ↦ if i = k then symplecticPlaneFactor Q b s k
          else symplecticPlaneFactor Q b s i) = symplecticPlaneFactor Q b s := by
        ext i; by_cases hik : i = k <;> simp [hik]
      rw [hl, prod_map_linear_at R _ k 1 1 _ _ (List.nodup_finRange m) (List.mem_finRange k), hid]
      simp [h1, h2]
    · have heq : zk * symplecticPlaneFactor Q b s k = symplecticPlaneFactor Q b s k * zk := by
        simp [symplecticPlaneFactor_def, h1, h2]
      simp [h1, h2, heq]
  have hvanish : ∀ s : Finset (Fin m ×ₗ Bool),
      (∃ k : Fin m, ((decide (toLex (k, false) ∈ s)) != (decide (toLex (k, true) ∈ s))) = true) →
        B_basis.repr (x : CliffordAlgebra Q) s = 0 := by
    rintro s ⟨k, hks⟩
    let zk := planeCasimir Q (fun j ↦ b (.inl j)) (fun j ↦ b (.inr j)) k
    let ad_k : CliffordAlgebra Q →ₗ[R] CliffordAlgebra Q :=
      LinearMap.mulLeft R (zk : CliffordAlgebra Q) - LinearMap.mulRight R (zk : CliffordAlgebra Q)
    have had_k_apply : ∀ t, ad_k (B_basis t) =
        if (decide (toLex (k, false) ∈ t)) != (decide (toLex (k, true) ∈ t)) then B_basis t
        else 0 := fun t ↦ had_basis k t
    have had_x : ad_k (x : CliffordAlgebra Q) = 0 := by
      change (zk : CliffordAlgebra Q) * x - x * zk = 0
      rw [← Subalgebra.coe_mul, ← Subalgebra.coe_mul, Subalgebra.mem_center_iff.mp hx zk, sub_self]
    have hcoord := congrArg (B_basis.coord s) had_x
    conv_lhs at hcoord => rw [← B_basis.sum_repr (x : CliffordAlgebra Q)]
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
  refine ⟨fun I ↦ B_basis.repr (x : CliffordAlgebra Q) (symplecticPairFinset I), Subtype.ext ?_⟩
  change (x : CliffordAlgebra Q) = (even Q).val _
  rw [map_sum]; conv_lhs => rw [← B_basis.sum_repr (x : CliffordAlgebra Q)]
  simp_rw [show ∀ I : Finset (Fin m),
      (even Q).val (B_basis.repr (x : CliffordAlgebra Q) (symplecticPairFinset I) •
        planeCasimirMonomial Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) I) =
      B_basis.repr (x : CliffordAlgebra Q) (symplecticPairFinset I) •
        B_basis (symplecticPairFinset I) from fun I ↦ by
    rw [map_smul, Subalgebra.coe_val, coe_planeCasimirMonomial_eq_symplecticOrderedBasis b hb I]]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image symplecticPairFinset)),
    Finset.sum_image (fun _ _ _ _ h ↦ symplecticPairFinset_injective h)]
  intro s _ hs_not
  have hex : ∃ k : Fin m,
      ((decide (toLex (k, false) ∈ s)) != (decide (toLex (k, true) ∈ s))) = true := by
    by_contra hno
    refine hs_not (Finset.mem_image.mpr ⟨Finset.univ.filter (fun k ↦ toLex (k, false) ∈ s),
      Finset.mem_univ _, Finset.ext fun p ↦ ?_⟩)
    rw [mem_symplecticPairFinset, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
    rcases hp : ofLex p with ⟨k, false | true⟩
    · have hp0 : p = toLex (k, false) := by rw [← toLex_ofLex p, hp]
      rw [hp0]
    · have hp0 : p = toLex (k, true) := by rw [← toLex_ofLex p, hp]
      rw [hp0]
      have hk := not_exists.mp hno k
      by_cases h1 : toLex (k, false) ∈ s <;> by_cases h2 : toLex (k, true) ∈ s <;> simp_all
  rw [hvanish s hex, zero_smul]

private def twoSingletonsFinset (J : Finset (Fin m)) (k : Fin m) (ck : Bool)
    (j : Fin m) (cj : Bool) : Finset (Fin m ×ₗ Bool) :=
  insert (toLex (k, ck)) (insert (toLex (j, cj)) (symplecticPairFinset J))

private lemma twoSingletonsFinset_eq_iff {J₁ J₂ : Finset (Fin m)} {k j : Fin m}
    (hkj : k ≠ j) (hk₁ : k ∉ J₁) (hj₁ : j ∉ J₁) (hk₂ : k ∉ J₂) (hj₂ : j ∉ J₂)
    {ck₁ cj₁ ck₂ cj₂ : Bool} :
    twoSingletonsFinset J₁ k ck₁ j cj₁ = twoSingletonsFinset J₂ k ck₂ j cj₂ ↔
      J₁ = J₂ ∧ ck₁ = ck₂ ∧ cj₁ = cj₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  have hmem := fun p ↦ Finset.ext_iff.mp h p
  refine ⟨Finset.ext fun i ↦ ?_,
    by simpa [twoSingletonsFinset, mem_symplecticPairFinset, hkj, hk₁, hk₂]
      using hmem (toLex (k, ck₁)),
    by simpa [twoSingletonsFinset, mem_symplecticPairFinset, hkj.symm, hj₁, hj₂]
      using hmem (toLex (j, cj₁))⟩
  by_cases hik : i = k
  · subst hik; simp [hk₁, hk₂]
  · by_cases hij : i = j
    · subst hij; simp [hj₁, hj₂]
    · simpa [twoSingletonsFinset, mem_symplecticPairFinset, hik, hij]
        using hmem (toLex (i, false))

private lemma coord_commutator_planeCasimirMonomial (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)))
    {k j : Fin m} (hkj : k ≠ j) {J₀ : Finset (Fin m)} (hkJ₀ : k ∉ J₀) (hjJ₀ : j ∉ J₀)
    (cj₀ : Bool) (I : Finset (Fin m)) :
    let B_basis := symplecticOrderedBasis b hb
    let w : CliffordAlgebra Q := ι Q (b (.inl k)) *
      (if cj₀ then ι Q (b (.inr j)) else ι Q (b (.inl j)))
    let mI := (planeCasimirMonomial Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) I :
      CliffordAlgebra Q)
    B_basis.coord (twoSingletonsFinset J₀ k false j cj₀) (mI * w - w * mI) =
      if (I.erase k).erase j = J₀ then
        (if cj₀ then (if (decide (k ∈ I)) != (decide (j ∈ I)) then 1 else 0)
        else (if k ∈ I ∨ j ∈ I then 1 else 0))
      else 0 := by
  intro B_basis w mI
  have hmI_eq : mI = ((List.finRange m).map
      (symplecticPlaneFactor Q b (symplecticPairFinset I))).prod := by
    rw [← symplecticOrderedBasis_eq_prod_planeFactor b hb,
      ← coe_planeCasimirMonomial_eq_symplecticOrderedBasis b hb]
  set J := (I.erase k).erase j
  have hkJ : k ∉ J := by simp [J, hkj]
  have hjJ : j ∉ J := by simp [J]
  have hpf_pair : ∀ (S : Finset (Fin m)) (u : Fin m),
      symplecticPlaneFactor Q b (symplecticPairFinset S) u =
        if u ∈ S then ι Q (b (.inl u)) * ι Q (b (.inr u)) else 1 := fun S u ↦ by
    rw [symplecticPlaneFactor_def]
    have hf1 : toLex (u, false) ∈ symplecticPairFinset S ↔ u ∈ S := mem_symplecticPairFinset
    have ht1 : toLex (u, true) ∈ symplecticPairFinset S ↔ u ∈ S := mem_symplecticPairFinset
    by_cases hu : u ∈ S <;> simp [hu, hf1.mpr, ht1.mpr, mt hf1.mp, mt ht1.mp]
  have hoff : ∀ i, i ≠ k → i ≠ j →
      symplecticPlaneFactor Q b (symplecticPairFinset I) i =
        symplecticPlaneFactor Q b (symplecticPairFinset J) i := by
    intro i hik hij; rw [hpf_pair, hpf_pair]; simp [J, hik, hij]
  have hcomm_inl : ∀ (s : Finset (Fin m ×ₗ Bool)) {u i : Fin m}, i ≠ u →
      ι Q (b (.inl u)) * symplecticPlaneFactor Q b s i =
        symplecticPlaneFactor Q b s i * ι Q (b (.inl u)) := by
    intro s u i hiu; rw [symplecticPlaneFactor_def]
    refine (Commute.mul_right ?_ ?_).eq <;> split_ifs
    · exact ι_comm_char2 (hb.2.1 u i hiu.symm)
    · exact Commute.one_right _
    · exact ι_comm_char2 (by simpa [hiu.symm] using hb.1 u i)
    · exact Commute.one_right _
  have hcomm_inr : ∀ (s : Finset (Fin m ×ₗ Bool)) {u i : Fin m}, i ≠ u →
      ι Q (b (.inr u)) * symplecticPlaneFactor Q b s i =
        symplecticPlaneFactor Q b s i * ι Q (b (.inr u)) := by
    intro s u i hiu; rw [symplecticPlaneFactor_def]
    refine (Commute.mul_right ?_ ?_).eq <;> split_ifs
    · exact ι_comm_char2 (by rw [QuadraticMap.polar_comm]; simpa [hiu] using hb.1 i u)
    · exact Commute.one_right _
    · exact ι_comm_char2 (hb.2.2 u i hiu.symm)
    · exact Commute.one_right _
  set vj : CliffordAlgebra Q := if cj₀ then ι Q (b (.inr j)) else ι Q (b (.inl j))
  have hcomm_vj : ∀ (s : Finset (Fin m ×ₗ Bool)) {i : Fin m}, i ≠ j →
      vj * symplecticPlaneFactor Q b s i = symplecticPlaneFactor Q b s i * vj := by
    intro s i hij; dsimp only [vj]; cases cj₀
    · exact hcomm_inl s hij
    · exact hcomm_inr s hij
  have hcomm_ek_vj : ι Q (b (.inl k)) * vj = vj * ι Q (b (.inl k)) := by
    dsimp only [vj]; cases cj₀
    · exact ι_comm_char2 (hb.2.1 k j hkj)
    · exact ι_comm_char2 (by simpa [hkj] using hb.1 k j)
  have hmI_right : mI * w = ((List.finRange m).map fun i ↦
      if i = k then symplecticPlaneFactor Q b (symplecticPairFinset I) k * ι Q (b (.inl k))
      else if i = j then symplecticPlaneFactor Q b (symplecticPairFinset I) j * vj
      else symplecticPlaneFactor Q b (symplecticPairFinset J) i).prod := by
    rw [hmI_eq, show w = ι Q (b (.inl k)) * vj from rfl, ← mul_assoc,
      prod_map_mul_at (ι Q (b (.inl k))) _ k (fun i hi ↦ (hcomm_inl _ hi).symm)
        (List.nodup_finRange m) (List.mem_finRange k),
      prod_map_mul_at vj _ j (fun i hi ↦ by
        by_cases hik : i = k
        · rw [hik, ite_eq_left rfl, mul_assoc, hcomm_ek_vj, ← mul_assoc, ← hcomm_vj _ hkj,
            mul_assoc]
        · rw [ite_eq_right hik]; exact (hcomm_vj _ hi).symm)
        (List.nodup_finRange m) (List.mem_finRange j)]
    congr 1; refine List.map_congr_left fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [hkj.symm]
    · by_cases hik : i = k
      · subst hik; simp [hkj]
      · rw [ite_eq_right hij, ite_eq_right hik, ite_eq_right hik, ite_eq_right hij, hoff i hik hij]
  have hmI_left : w * mI = ((List.finRange m).map fun i ↦
      if i = k then ι Q (b (.inl k)) * symplecticPlaneFactor Q b (symplecticPairFinset I) k
      else if i = j then vj * symplecticPlaneFactor Q b (symplecticPairFinset I) j
      else symplecticPlaneFactor Q b (symplecticPairFinset J) i).prod := by
    rw [hmI_eq, show w = ι Q (b (.inl k)) * vj from rfl, mul_assoc,
      mul_prod_map_at vj _ j (fun i hi ↦ hcomm_vj _ hi)
        (List.nodup_finRange m) (List.mem_finRange j),
      mul_prod_map_at (ι Q (b (.inl k))) _ k (fun i hi ↦ by
        by_cases hij : i = j
        · rw [hij, ite_eq_left rfl, ← mul_assoc, hcomm_ek_vj, mul_assoc, hcomm_inl _ hkj.symm,
            ← mul_assoc]
        · rw [ite_eq_right hij]; exact hcomm_inl _ hi)
        (List.nodup_finRange m) (List.mem_finRange k)]
    congr 1; refine List.map_congr_left fun i _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [hkj]
    · by_cases hij : i = j
      · subst hij; simp [hkj.symm]
      · rw [ite_eq_right hik, ite_eq_right hij, ite_eq_right hik, ite_eq_right hij, hoff i hik hij]
  have hcoord2 : ∀ rk sk rj sj : R,
      B_basis.coord (twoSingletonsFinset J₀ k false j cj₀)
        (((List.finRange m).map fun i ↦
          if i = k then rk • ι Q (b (.inl k)) + sk • ι Q (b (.inr k))
          else if i = j then rj • ι Q (b (.inl j)) + sj • ι Q (b (.inr j))
          else symplecticPlaneFactor Q b (symplecticPairFinset J) i).prod) =
        if J = J₀ then rk * (if cj₀ then sj else rj) else 0 := by
    intro rk sk rj sj
    rw [prod_map_linear_at R _ k rk sk _ _ (List.nodup_finRange m) (List.mem_finRange k)]
    have hexp_j : ∀ uk : CliffordAlgebra Q,
        ((List.finRange m).map fun i ↦
          if i = k then uk
          else if i = j then rj • ι Q (b (.inl j)) + sj • ι Q (b (.inr j))
          else symplecticPlaneFactor Q b (symplecticPairFinset J) i).prod =
        rj • ((List.finRange m).map fun i ↦
          if i = k then uk else if i = j then ι Q (b (.inl j))
          else symplecticPlaneFactor Q b (symplecticPairFinset J) i).prod +
        sj • ((List.finRange m).map fun i ↦
          if i = k then uk else if i = j then ι Q (b (.inr j))
          else symplecticPlaneFactor Q b (symplecticPairFinset J) i).prod := by
      intro uk
      have hsw : ∀ w : CliffordAlgebra Q,
          (fun i ↦ if i = k then uk else if i = j then w
            else symplecticPlaneFactor Q b (symplecticPairFinset J) i) =
          (fun i ↦ if i = j then w else if i = k then uk
            else symplecticPlaneFactor Q b (symplecticPairFinset J) i) := by
        intro w; ext i; by_cases hik : i = k
        · subst hik; rw [ite_eq_left rfl, ite_eq_right hkj, ite_eq_left rfl]
        · simp [hik]
      rw [hsw, prod_map_linear_at R _ j rj sj _ _ (List.nodup_finRange m) (List.mem_finRange j),
        ← hsw, ← hsw]
    rw [hexp_j, hexp_j]
    have hbasis_eq : ∀ ck cj : Bool,
        ((List.finRange m).map fun i ↦
          if i = k then (if ck then ι Q (b (.inr k)) else ι Q (b (.inl k)))
          else if i = j then (if cj then ι Q (b (.inr j)) else ι Q (b (.inl j)))
          else symplecticPlaneFactor Q b (symplecticPairFinset J) i).prod =
        B_basis (twoSingletonsFinset J k ck j cj) := by
      intro ck cj; rw [symplecticOrderedBasis_eq_prod_planeFactor b hb]; congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      have hmem : ∀ (u : Fin m) (c : Bool),
          toLex (u, c) ∈ twoSingletonsFinset J k ck j cj ↔
            (u = k ∧ c = ck) ∨ (u = j ∧ c = cj) ∨ u ∈ J := fun u c ↦ by
        simp [twoSingletonsFinset, mem_symplecticPairFinset]
      by_cases hik : i = k
      · subst hik
        simp only [↓reduceIte, symplecticPlaneFactor_def, hmem i false, hmem i true, true_and,
          hkj, false_and, hkJ, or_false]
        cases ck <;> simp
      · by_cases hij : i = j
        · subst hij
          simp only [hik, ↓reduceIte, symplecticPlaneFactor_def, hmem i false, hmem i true,
            false_and, true_and, hjJ, or_false, false_or]
          cases cj <;> simp
        · rw [ite_eq_right hik, ite_eq_right hij, hpf_pair J i]
          simp only [symplecticPlaneFactor_def, hmem i false, hmem i true, hik, hij, false_and,
            false_or]
          by_cases hiJ : i ∈ J <;> simp [hiJ]
    have h00 := hbasis_eq false false; have h01 := hbasis_eq false true
    have h10 := hbasis_eq true false; have h11 := hbasis_eq true true
    simp only [Bool.false_eq_true, ↓reduceIte] at h00 h01 h10 h11
    rw [h00, h01, h10, h11]
    dsimp only [B_basis]
    simp only [map_add, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, twoSingletonsFinset_eq_iff hkj hkJ₀ hjJ₀ hkJ hjJ]
    by_cases hJJ : J = J₀
    · subst hJJ; cases cj₀ <;> simp
    · simp [hJJ, Ne.symm hJJ]
  have hloc_r_inl : ∀ u : Fin m,
      symplecticPlaneFactor Q b (symplecticPairFinset I) u * ι Q (b (.inl u)) =
        (1 : R) • ι Q (b (.inl u)) + (if u ∈ I then Q (b (.inl u)) else 0) • ι Q (b (.inr u)) := by
    intro u; rw [hpf_pair I u]; by_cases hu : u ∈ I
    · simp only [hu, ↓reduceIte, one_smul]
      have hsw : ι Q (b (.inl u)) * ι Q (b (.inr u)) + ι Q (b (.inr u)) * ι Q (b (.inl u)) = 1 :=
        by simpa [hb.1 u u] using ι_mul_ι_add_swap (Q := Q) (b (.inl u)) (b (.inr u))
      rw [mul_assoc, eq_sub_of_add_eq' hsw, mul_sub, mul_one, ← mul_assoc, ι_sq_scalar,
        Algebra.smul_def, char2_sub_eq_add (R := R)]
    · simp [hu]
  have hloc_l_inl : ∀ u : Fin m,
      ι Q (b (.inl u)) * symplecticPlaneFactor Q b (symplecticPairFinset I) u =
        (if u ∈ I then 0 else (1 : R)) • ι Q (b (.inl u)) +
          (if u ∈ I then Q (b (.inl u)) else 0) • ι Q (b (.inr u)) := by
    intro u; rw [hpf_pair I u]; by_cases hu : u ∈ I
    · simp only [hu, ↓reduceIte, zero_smul, zero_add]
      rw [← mul_assoc, ι_sq_scalar, Algebra.smul_def]
    · simp [hu]
  have hloc_r_inr : ∀ u : Fin m,
      symplecticPlaneFactor Q b (symplecticPairFinset I) u * ι Q (b (.inr u)) =
        (if u ∈ I then Q (b (.inr u)) else 0) • ι Q (b (.inl u)) +
          (if u ∈ I then 0 else (1 : R)) • ι Q (b (.inr u)) := by
    intro u; rw [hpf_pair I u]; by_cases hu : u ∈ I
    · simp only [hu, ↓reduceIte, zero_smul, add_zero]
      rw [mul_assoc, ι_sq_scalar, ← Algebra.commutes, Algebra.smul_def]
    · simp [hu]
  have hloc_l_inr : ∀ u : Fin m,
      ι Q (b (.inr u)) * symplecticPlaneFactor Q b (symplecticPairFinset I) u =
        (if u ∈ I then Q (b (.inr u)) else 0) • ι Q (b (.inl u)) + (1 : R) • ι Q (b (.inr u)) := by
    intro u; rw [hpf_pair I u]; by_cases hu : u ∈ I
    · simp only [hu, ↓reduceIte, one_smul]
      have hsw : ι Q (b (.inl u)) * ι Q (b (.inr u)) + ι Q (b (.inr u)) * ι Q (b (.inl u)) = 1 :=
        by simpa [hb.1 u u] using ι_mul_ι_add_swap (Q := Q) (b (.inl u)) (b (.inr u))
      rw [eq_sub_of_add_eq hsw, mul_sub, mul_one, ← mul_assoc, ι_sq_scalar, Algebra.smul_def,
        char2_sub_eq_add (R := R), add_comm]
    · simp [hu]
  rw [map_sub, hmI_right, hmI_left, hloc_r_inl k, hloc_l_inl k]
  cases cj₀
  · have hvj : vj = ι Q (b (.inl j)) := rfl
    rw [hvj, hloc_r_inl j, hloc_l_inl j, hcoord2, hcoord2]
    change (if J = J₀ then _ else 0) - (if J = J₀ then _ else 0) = if J = J₀ then _ else 0
    by_cases hJJ : J = J₀
    · rw [ite_eq_left hJJ, ite_eq_left hJJ, ite_eq_left hJJ]
      by_cases hkI : k ∈ I <;> by_cases hjI : j ∈ I <;> simp [hkI, hjI]
    · rw [ite_eq_right hJJ, ite_eq_right hJJ, ite_eq_right hJJ, sub_zero]
  · have hvj : vj = ι Q (b (.inr j)) := rfl
    rw [hvj, hloc_r_inr j, hloc_l_inr j, hcoord2, hcoord2]
    change (if J = J₀ then _ else 0) - (if J = J₀ then _ else 0) = if J = J₀ then _ else 0
    by_cases hJJ : J = J₀
    · rw [ite_eq_left hJJ, ite_eq_left hJJ, ite_eq_left hJJ]
      by_cases hkI : k ∈ I <;> by_cases hjI : j ∈ I <;>
        simp [hkI, hjI, CharTwo.sub_eq_add]
    · rw [ite_eq_right hJJ, ite_eq_right hJJ, ite_eq_right hJJ, sub_zero]

/-- Over any commutative ring `R` of characteristic `2`, for a symplectic polar basis `b` of
half-rank `m ≥ 1`, `Subalgebra.center R (even Q) = Algebra.adjoin R {casimirArf}`. -/
theorem center_even_eq_adjoin_casimirArf_of_charTwo (hm : 0 < m)
    (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) :
    Subalgebra.center R (even Q) =
      Algebra.adjoin R
        ({casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))} : Set (even Q)) := by
  let e := fun i ↦ b (.inl i); let f := fun i ↦ b (.inr i)
  refine le_antisymm ?_
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr (casimirArf_mem_center b hb)))
  intro x hx; obtain ⟨α, rfl⟩ := exists_sum_planeCasimirMonomial_of_mem_center b hb hx
  let B_basis := symplecticOrderedBasis b hb
  have heq_pair : ∀ {k j : Fin m} (hkj : k ≠ j) {J₀ : Finset (Fin m)}
      (hkJ₀ : k ∉ J₀) (hjJ₀ : j ∉ J₀),
      α (insert k J₀) + α (insert j J₀) = 0 ∧
        α (insert k J₀) + α (insert j J₀) + α (insert k (insert j J₀)) = 0 := by
    intro k j hkj J₀ hkJ₀ hjJ₀
    have hsum_coord : ∀ cj₀ : Bool,
        ∑ I : Finset (Fin m), α I *
          B_basis.coord (twoSingletonsFinset J₀ k false j cj₀)
            ((planeCasimirMonomial Q e f I : CliffordAlgebra Q) *
                (ι Q (e k) * (if cj₀ then ι Q (f j) else ι Q (e j))) -
              (ι Q (e k) * (if cj₀ then ι Q (f j) else ι Q (e j))) *
                (planeCasimirMonomial Q e f I : CliffordAlgebra Q)) = 0 := fun cj₀ ↦ by
      let w_even : even Q :=
        if cj₀ then (even.ι Q).bilin (e k) (f j) else (even.ι Q).bilin (e k) (e j)
      have hw_coe : (w_even : CliffordAlgebra Q) =
          ι Q (e k) * (if cj₀ then ι Q (f j) else ι Q (e j)) := by
        cases cj₀ <;> simp [w_even, coe_even_ι_bilin]
      have hcomm : (even Q).val (∑ I, α I • planeCasimirMonomial Q e f I) * w_even -
          w_even * (even Q).val (∑ I, α I • planeCasimirMonomial Q e f I) = 0 := by
        change ((∑ I, α I • planeCasimirMonomial Q e f I : even Q) : CliffordAlgebra Q) * w_even -
          w_even * ((∑ I, α I • planeCasimirMonomial Q e f I : even Q) : CliffordAlgebra Q) = 0
        rw [← Subalgebra.coe_mul, ← Subalgebra.coe_mul,
          Subalgebra.mem_center_iff.mp hx w_even, sub_self]
      rw [hw_coe, map_sum] at hcomm
      have hc := congrArg (B_basis.coord (twoSingletonsFinset J₀ k false j cj₀)) hcomm
      dsimp only [B_basis] at hc ⊢
      simpa only [Subalgebra.coe_val, map_smul, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm, ← smul_sub, map_sum,
        smul_eq_mul, map_zero] using hc
    let S4 : Finset (Finset (Fin m)) := {J₀, insert k J₀, insert j J₀, insert k (insert j J₀)}
    have hmem_S4 : ∀ I : Finset (Fin m), (I.erase k).erase j = J₀ ↔ I ∈ S4 := fun I ↦ by
      simp only [S4, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hI ↦ ?_, ?_⟩
      · by_cases hkI : k ∈ I <;> by_cases hjI : j ∈ I
        · exact Or.inr (Or.inr (Or.inr (by
            rw [← hI, Finset.insert_erase (Finset.mem_erase.mpr ⟨hkj.symm, hjI⟩),
              Finset.insert_erase hkI])))
        · exact Or.inr (Or.inl (by
            rw [← hI, Finset.erase_eq_of_notMem (mt Finset.mem_of_mem_erase hjI),
              Finset.insert_erase hkI]))
        · exact Or.inr (Or.inr (Or.inl (by
            rw [← hI, Finset.erase_eq_of_notMem hkI, Finset.insert_erase hjI])))
        · exact Or.inl (by rw [← hI, Finset.erase_eq_of_notMem hkI, Finset.erase_eq_of_notMem hjI])
      · rintro (rfl | rfl | rfl | rfl)
        · rw [Finset.erase_eq_of_notMem hkJ₀, Finset.erase_eq_of_notMem hjJ₀]
        · rw [Finset.erase_insert hkJ₀, Finset.erase_eq_of_notMem hjJ₀]
        · rw [Finset.erase_insert_of_ne hkj.symm, Finset.erase_eq_of_notMem hkJ₀,
            Finset.erase_insert hjJ₀]
        · rw [Finset.erase_insert (by simp [hkj, hkJ₀]), Finset.erase_insert hjJ₀]
    have hne1 : J₀ ≠ insert k J₀ := fun h ↦ hkJ₀ (h ▸ Finset.mem_insert_self k J₀)
    have hne2 : J₀ ≠ insert j J₀ := fun h ↦ hjJ₀ (h ▸ Finset.mem_insert_self j J₀)
    have hne3 : J₀ ≠ insert k (insert j J₀) := fun h ↦ hkJ₀ (h ▸ Finset.mem_insert_self k _)
    have hne4 : insert k J₀ ≠ insert j J₀ := fun h ↦ by
      have : k ∈ insert j J₀ := h ▸ Finset.mem_insert_self k J₀
      simp [hkj, hkJ₀] at this
    have hne5 : insert k J₀ ≠ insert k (insert j J₀) := fun h ↦ by
      have : j ∈ insert k J₀ := h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self j J₀)
      simp [hkj.symm, hjJ₀] at this
    have hne6 : insert j J₀ ≠ insert k (insert j J₀) := fun h ↦ by
      have : k ∈ insert j J₀ := h ▸ Finset.mem_insert_self k _; simp [hkj, hkJ₀] at this
    have hc_t : ∑ I : Finset (Fin m), α I * (if (I.erase k).erase j = J₀ then
        (if (decide (k ∈ I)) != (decide (j ∈ I)) then (1 : R) else 0) else 0) = 0 := by
      refine (Finset.sum_congr rfl fun I _ ↦ congrArg (α I * ·) ?_).symm.trans (hsum_coord true)
      exact coord_commutator_planeCasimirMonomial b hb hkj hkJ₀ hjJ₀ true I
    have hc_f : ∑ I : Finset (Fin m), α I * (if (I.erase k).erase j = J₀ then
        (if k ∈ I ∨ j ∈ I then (1 : R) else 0) else 0) = 0 := by
      refine (Finset.sum_congr rfl fun I _ ↦ congrArg (α I * ·) ?_).symm.trans (hsum_coord false)
      exact coord_commutator_planeCasimirMonomial b hb hkj hkJ₀ hjJ₀ false I
    have hrest : ∀ g : Finset (Fin m) → R,
        (∑ I : Finset (Fin m), α I * (if (I.erase k).erase j = J₀ then g I else 0)) =
          ∑ I ∈ S4, α I * g I := fun g ↦ by
      rw [← Finset.sum_subset (Finset.subset_univ S4)]
      · exact Finset.sum_congr rfl fun I hI ↦ by rw [ite_eq_left ((hmem_S4 I).mpr hI)]
      · intro I _ hnot; rw [ite_eq_right (mt (hmem_S4 I).mp hnot), mul_zero]
    rw [hrest] at hc_t hc_f
    simp only [S4, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      hne1, hne2, hne3, hne4, hne5, hne6, or_self, not_false_eq_true, Finset.sum_singleton,
      hkJ₀, hjJ₀, hkj, hkj.symm, true_or, or_true, decide_true, decide_false] at hc_t hc_f
    exact ⟨by simpa [add_assoc] using hc_t, by simpa [add_assoc] using hc_f⟩
  let i₀ : Fin m := ⟨0, hm⟩
  have hα_card2 : ∀ I : Finset (Fin m), 2 ≤ I.card → α I = 0 := fun I hI ↦ by
    obtain ⟨k, hkI, j, hjI, hkj⟩ := Finset.one_lt_card.mp hI
    let J₀ := (I.erase k).erase j
    obtain ⟨hA, hBeq⟩ := heq_pair hkj (show k ∉ J₀ by simp [J₀, hkj]) (show j ∉ J₀ by simp [J₀])
    rw [hA, zero_add, show insert k (insert j J₀) = I by
      dsimp only [J₀]
      rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hkj.symm, hjI⟩), Finset.insert_erase hkI]]
      at hBeq
    exact hBeq
  have hα_sing : ∀ j : Fin m, α {j} = α {i₀} := fun j ↦ by
    by_cases hji : j = i₀
    · rw [hji]
    · exact CharTwo.add_eq_zero.mp
        (by simpa using (heq_pair hji (Finset.notMem_empty j) (Finset.notMem_empty i₀)).1)
  have hm_sing : ∀ j : Fin m, planeCasimirMonomial Q e f {j} = planeCasimir Q e f j := fun j ↦ by
    have hprod_one : ∀ l : List (Fin m), l.Nodup → j ∈ l →
        (l.map fun i ↦ if i = j then planeCasimir Q e f i else 1).prod = planeCasimir Q e f j := by
      intro l; induction l with
      | nil => intro _ h; nomatch h
      | cons a t iht =>
        intro hnod hjl
        obtain ⟨ha_not, ht_nod⟩ := List.nodup_cons.mp hnod
        simp only [List.map_cons, List.prod_cons]
        by_cases haj : a = j
        · subst haj
          rw [ite_eq_left rfl, List.prod_eq_one fun y hy ↦ by
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
            simp [show z ≠ a from fun h ↦ ha_not (h ▸ hz)], mul_one]
        · rw [ite_eq_right haj, one_mul]
          exact iht ht_nod ((List.mem_cons.mp hjl).resolve_left (Ne.symm haj))
    simpa [planeCasimirMonomial_def] using hprod_one (List.finRange m)
      (List.nodup_finRange m) (List.mem_finRange j)
  have hsplit : ∑ I : Finset (Fin m), α I • planeCasimirMonomial Q e f I =
      algebraMap R (even Q) (α ∅) + α {i₀} • casimirArf Q e f := by
    rw [casimirArf_eq_sum_charTwo Q e f, Finset.smul_sum, Algebra.algebraMap_eq_smul_one]
    have hpart : (Finset.univ : Finset (Finset (Fin m))) =
        insert ∅ (Finset.univ.image (fun j : Fin m ↦ ({j} : Finset (Fin m))) ∪
          Finset.univ.filter (fun I : Finset (Fin m) ↦ 2 ≤ I.card)) := by
      ext I; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, true_and, true_iff]
      rcases Nat.lt_trichotomy I.card 1 with h0 | h1 | h2
      · exact Or.inl (Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0))
      · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1; exact Or.inr (Or.inl ⟨j, rfl⟩)
      · exact Or.inr (Or.inr h2)
    have hnot_empty : (∅ : Finset (Fin m)) ∉
        Finset.univ.image (fun j : Fin m ↦ ({j} : Finset (Fin m))) ∪
          Finset.univ.filter (fun I : Finset (Fin m) ↦ 2 ≤ I.card) := by
      simp
    have hdisj : Disjoint (Finset.univ.image fun j : Fin m ↦ ({j} : Finset (Fin m)))
        (Finset.univ.filter fun I : Finset (Fin m) ↦ 2 ≤ I.card) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h1
        exact absurd (Finset.mem_filter.mp h2).2 (by simp)
    have hzero2 : ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) ↦ 2 ≤ I.card),
        α I • planeCasimirMonomial Q e f I = 0 :=
      Finset.sum_eq_zero fun I hI ↦ by rw [hα_card2 I (Finset.mem_filter.mp hI).2, zero_smul]
    rw [hpart, Finset.sum_insert hnot_empty, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h), hzero2, add_zero,
      planeCasimirMonomial_empty]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hα_sing j, hm_sing j]
  rw [hsplit]
  exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _)

end CharTwoCenter

section CharTwoArfField

variable {K : Type*} [Field K] [CharP K 2]

/-- Over a field `K` of characteristic `2`, for a symplectic polar basis `b` of positive half-rank
`0 < m`, `Subalgebra.center K (even Q) = Algebra.adjoin K {casimirArf}`. -/
theorem center_even_eq_adjoin_casimirArf {M : Type*} [AddCommGroup M] [Module K M]
    {Q : QuadraticForm K M} {m : ℕ} (hm : 0 < m) (b : Module.Basis (Fin m ⊕ Fin m) K M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) :
    Subalgebra.center K (even Q) =
      Algebra.adjoin K
        ({casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))} : Set (even Q)) :=
  center_even_eq_adjoin_casimirArf_of_charTwo hm b hb

/-- Over a field `K` of characteristic `2`, for a symplectic polar basis `b` of positive half-rank
`0 < m`, `Module.finrank K (Subalgebra.center K (even Q)) = 2`. -/
theorem finrank_center_even_charTwo {M : Type*} [AddCommGroup M] [Module K M]
    {Q : QuadraticForm K M} {m : ℕ} (hm : 0 < m) (b : Module.Basis (Fin m ⊕ Fin m) K M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) :
    Module.finrank K (Subalgebra.center K (even Q)) = 2 := by
  let z := casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))
  have hcenter := center_even_eq_adjoin_casimirArf hm b hb
  have hind := linearIndependent_one_casimirArf hm b hb
  let v : Fin 2 → Subalgebra.center K (even Q) := ![1, ⟨z, casimirArf_mem_center b hb⟩]
  have hv_ind : LinearIndependent K v := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    have hg' := congrArg (Subtype.val : Subalgebra.center K (even Q) → even Q) hg
    simp only [Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_one, ZeroMemClass.coe_zero] at hg'
    exact Fintype.linearIndependent_iff.mp hind g (by simpa [Fin.sum_univ_two] using hg')
  have hv_span : ⊤ ≤ Submodule.span K (Set.range v) := by
    rintro ⟨w, hw⟩ -
    obtain ⟨a, c, rfl⟩ := adjoin_singleton_quadratic_mem (casimirArf_sq_sub_self hb) (hcenter ▸ hw)
    have hw_eq : (⟨algebraMap K (even Q) a + c • z, hw⟩ : Subalgebra.center K (even Q)) =
        a • v 0 + c • v 1 := Subtype.ext (by simp [v, Algebra.algebraMap_eq_smul_one])
    rw [hw_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  exact (Module.finrank_eq_card_basis (Module.Basis.mk hv_ind hv_span)).trans (Fintype.card_fin 2)

/-- Isometry transport of Arf scalars over any characteristic-`2` integral domain `R` (in
particular, any field of characteristic `2`): for any quadratic isometry equivalence
`φ : Q.IsometryEquiv Q'` between spaces with symplectic polar bases `(b, hb)` and `(b', hb')`,
`arfScalar Q' - arfScalar Q ∈ (ExpChar.artinSchreierHom R 2).range`. -/
theorem arfScalar_sub_mem_artinSchreier {R M N : Type*} [CommRing R] [IsDomain R] [CharP R 2]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {Q : QuadraticForm R M} {Q' : QuadraticForm R N}
    {m m' : ℕ} (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)))
    (b' : Module.Basis (Fin m' ⊕ Fin m') R N)
    (hb' : Q'.IsSymplecticPolarFrame (fun i ↦ b' (.inl i)) (fun i ↦ b' (.inr i)))
    (φ : Q.IsometryEquiv Q') :
    arfScalar Q' (fun i ↦ b' (.inl i)) (fun i ↦ b' (.inr i)) -
        arfScalar Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) ∈
      (ExpChar.artinSchreierHom R 2).range := by
  have hmm' : m = m' := by
    have hcard := LinearEquiv.finrank_eq φ.toLinearEquiv
    rw [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis b'] at hcard
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard; omega
  subst hmm'
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [arfScalar_zero]
  let _ : Module.Free R N := Module.Free.of_basis b'
  let z := casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))
  let z' := casimirArf Q' (fun i ↦ b' (.inl i)) (fun i ↦ b' (.inr i))
  let Δ := arfScalar Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))
  let Δ' := arfScalar Q' (fun i ↦ b' (.inl i)) (fun i ↦ b' (.inr i))
  let ψ := evenEquivOfIsometry φ
  have hψz : ψ z ∈ Algebra.adjoin R ({z'} : Set (even Q')) := by
    rw [← center_even_eq_adjoin_casimirArf_of_charTwo hm b' hb', Subalgebra.mem_center_iff]
    intro u; rw [← ψ.apply_symm_apply u, ← map_mul, ← map_mul,
      Subalgebra.mem_center_iff.mp (casimirArf_mem_center b hb) (ψ.symm u)]
  obtain ⟨a, c, hac⟩ := adjoin_singleton_quadratic_mem (casimirArf_sq_sub_self hb') hψz
  have hc1 : c = 1 := by
    have h2ac := isometryEquiv_intertwine_scalar hm b hb b' hb' φ hac
    rwa [CharTwo.two_eq_zero, zero_mul, zero_add] at h2ac
  subst hc1; rw [one_smul] at hac
  have hsq1 : (ψ z) ^ 2 + ψ z = algebraMap R (even Q') Δ := by
    simpa [Δ, z] using congrArg ψ (casimirArf_sq_add_self_charTwo Q hb)
  have h2z : z' * algebraMap R (even Q') a + z' * algebraMap R (even Q') a = 0 := by
    rw [← two_mul, char2_two_zero (R := R), zero_mul]
  have hexp : (algebraMap R (even Q') a + z') ^ 2 + (algebraMap R (even Q') a + z') =
      algebraMap R (even Q') (a ^ 2 + a) + (z' ^ 2 + z') := by
    calc (algebraMap R (even Q') a + z') ^ 2 + (algebraMap R (even Q') a + z')
        = (algebraMap R (even Q') a ^ 2 + algebraMap R (even Q') a) +
            (z' * algebraMap R (even Q') a + z' * algebraMap R (even Q') a) + (z' ^ 2 + z') := by
          rw [sq, add_mul, mul_add, mul_add, Algebra.commutes a z', ← sq, ← sq]; abel
      _ = algebraMap R (even Q') (a ^ 2 + a) + (z' ^ 2 + z') := by
          rw [h2z, add_zero, map_add, map_pow]
  rw [hac, hexp, casimirArf_sq_add_self_charTwo Q' hb', ← map_add] at hsq1
  have hΔ : (a ^ 2 + a) + Δ' = Δ := by
    have hval := congrArg (Subtype.val : even Q' → CliffordAlgebra Q') hsq1
    simp only [Subalgebra.coe_algebraMap] at hval
    exact algebraMap_injective_of_free Q' hval
  refine ⟨a, ?_⟩
  rw [ExpChar.artinSchreierHom_apply, CharTwo.sub_eq_add, CharTwo.sub_eq_add]
  calc a ^ 2 + a = ((a ^ 2 + a) + Δ') + Δ' := by
        rw [add_assoc, ← two_mul, CharTwo.two_eq_zero (R := R), zero_mul, add_zero]
    _ = Δ' + Δ := by rw [hΔ, add_comm]

end CharTwoArfField

end CliffordAlgebra

/-! ### 2. Intrinsic Arf invariant and `ZMod 2` separation witness -/

namespace QuadraticForm

section ArfInvariant

/-- The intrinsic characteristic-`2` *Arf invariant* `Arf(Q) ∈ R ⧸ ℘(R)` of a quadratic form `Q`
over a commutative ring `R` of exponential characteristic `2` admitting a symplectic polar basis
`h : Q.HasSymplecticPolarBasis`. -/
@[expose] noncomputable def arfInvariant {R M : Type*} [CommRing R] [ExpChar R 2]
    [AddCommGroup M] [Module R M] (Q : QuadraticForm R M) (h : Q.HasSymplecticPolarBasis) :
    R ⧸ (ExpChar.artinSchreierHom R 2).range :=
  let b := Exists.choose (Exists.choose_spec h)
  QuotientAddGroup.mk' (ExpChar.artinSchreierHom R 2).range
    (CliffordAlgebra.arfScalar Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)))

/-- Defining formula for `QuadraticForm.arfInvariant`. -/
theorem arfInvariant_def {R M : Type*} [CommRing R] [ExpChar R 2] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (h : Q.HasSymplecticPolarBasis) :
    Q.arfInvariant h =
      QuotientAddGroup.mk' (ExpChar.artinSchreierHom R 2).range
        (CliffordAlgebra.arfScalar Q
          (fun i ↦ Exists.choose (Exists.choose_spec h) (.inl i))
          (fun i ↦ Exists.choose (Exists.choose_spec h) (.inr i))) := rfl

variable {R M N : Type*} [CommRing R] [IsDomain R] [CharP R 2]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Evaluating `arfInvariant` in any symplectic polar basis `b` yields the coset of `arfScalar` in
`R ⧸ (ExpChar.artinSchreierHom R 2).range`. -/
theorem arfInvariant_eq_mk {Q : QuadraticForm R M} (h : Q.HasSymplecticPolarBasis)
    {m : ℕ} (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) :
    Q.arfInvariant h =
      QuotientAddGroup.mk' (ExpChar.artinSchreierHom R 2).range
        (CliffordAlgebra.arfScalar Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) := by
  rw [arfInvariant_def, QuotientAddGroup.mk'_eq_mk']
  have hmem := CliffordAlgebra.arfScalar_sub_mem_artinSchreier
    (Exists.choose (Exists.choose_spec h)) (Exists.choose_spec (Exists.choose_spec h))
    b hb (QuadraticMap.IsometryEquiv.refl Q)
  exact ⟨_, hmem, add_sub_cancel _ _⟩

/-- Isometry invariance of `arfInvariant` over any characteristic-`2` integral domain `R` (in
particular, over every field of characteristic `2`). -/
theorem arfInvariant_eq_of_isometryEquiv {Q : QuadraticForm R M} {Q' : QuadraticForm R N}
    (h : Q.HasSymplecticPolarBasis) (h' : Q'.HasSymplecticPolarBasis)
    (φ : Q.IsometryEquiv Q') : Q.arfInvariant h = Q'.arfInvariant h' := by
  rw [arfInvariant_def, arfInvariant_def, QuotientAddGroup.mk'_eq_mk']
  have hmem := CliffordAlgebra.arfScalar_sub_mem_artinSchreier
    (Exists.choose (Exists.choose_spec h)) (Exists.choose_spec (Exists.choose_spec h))
    (Exists.choose (Exists.choose_spec h')) (Exists.choose_spec (Exists.choose_spec h')) φ
  exact ⟨_, hmem, add_sub_cancel _ _⟩

/-- Additivity of `arfInvariant` under orthogonal direct sums `Q₁.prod Q₂`. -/
theorem arfInvariant_prod {Q₁ : QuadraticForm R M} {Q₂ : QuadraticForm R N}
    (h₁ : Q₁.HasSymplecticPolarBasis) (h₂ : Q₂.HasSymplecticPolarBasis) :
    arfInvariant (Q₁.prod Q₂) (h₁.prod h₂) = arfInvariant Q₁ h₁ + arfInvariant Q₂ h₂ := by
  have h₁' := h₁; have h₂' := h₂
  obtain ⟨m₁, b₁, hb₁⟩ := h₁'; obtain ⟨m₂, b₂, hb₂⟩ := h₂'
  have hB_symp : IsSymplecticPolarFrame (Q₁.prod Q₂)
      (fun i ↦ prodSymplecticBasis b₁ b₂ (.inl i))
      (fun i ↦ prodSymplecticBasis b₁ b₂ (.inr i)) := by
    rw [prodSymplecticBasis_inl, prodSymplecticBasis_inr]; exact hb₁.prod hb₂
  have hsum : CliffordAlgebra.arfScalar (Q₁.prod Q₂)
      (fun i ↦ prodSymplecticBasis b₁ b₂ (.inl i))
      (fun i ↦ prodSymplecticBasis b₁ b₂ (.inr i)) =
      CliffordAlgebra.arfScalar Q₁ (fun i ↦ b₁ (.inl i)) (fun i ↦ b₁ (.inr i)) +
        CliffordAlgebra.arfScalar Q₂ (fun i ↦ b₂ (.inl i)) (fun i ↦ b₂ (.inr i)) := by
    rw [prodSymplecticBasis_inl, prodSymplecticBasis_inr,
      CliffordAlgebra.arfScalar_eq_sum_charTwo, CliffordAlgebra.arfScalar_eq_sum_charTwo,
      CliffordAlgebra.arfScalar_eq_sum_charTwo, Fin.sum_univ_add]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [Fin.append_left]
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.append_right]
  rw [arfInvariant_eq_mk (h₁.prod h₂) (prodSymplecticBasis b₁ b₂) hB_symp,
    arfInvariant_eq_mk h₁ b₁ hb₁, arfInvariant_eq_mk h₂ b₂ hb₂, ← map_add, hsum]

end ArfInvariant

section ZMod2Separation

/-- The hyperbolic form `zmod2HyperbolicForm` on `Fin 2 → ZMod 2` has Arf invariant `0`. -/
@[simp]
theorem arfInvariant_zmod2HyperbolicForm :
    zmod2HyperbolicForm.arfInvariant hasSymplecticPolarBasis_zmod2HyperbolicForm = 0 := by
  rw [arfInvariant_eq_mk hasSymplecticPolarBasis_zmod2HyperbolicForm zmod2Fin2Basis
    isSymplecticPolarFrame_zmod2HyperbolicForm, CliffordAlgebra.arfScalar_one,
    zmod2Fin2Basis_inl_zero, zmod2HyperbolicForm_apply]
  simp

/-- The anisotropic norm form `zmod2AnisotropicForm` on `Fin 2 → ZMod 2` has nonzero Arf
invariant. -/
theorem arfInvariant_zmod2AnisotropicForm_ne_zero :
    zmod2AnisotropicForm.arfInvariant hasSymplecticPolarBasis_zmod2AnisotropicForm ≠ 0 := by
  rw [arfInvariant_eq_mk hasSymplecticPolarBasis_zmod2AnisotropicForm zmod2Fin2Basis
    isSymplecticPolarFrame_zmod2AnisotropicForm, CliffordAlgebra.arfScalar_one,
    zmod2Fin2Basis_inl_zero, zmod2Fin2Basis_inr_zero,
    show zmod2AnisotropicForm ![1, 0] * zmod2AnisotropicForm ![0, 1] = 1 by decide]
  intro hzero
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hzero
  obtain ⟨x, hx⟩ := hzero
  rw [ExpChar.artinSchreierHom_apply] at hx
  revert hx; revert x; decide

/-- Separation witness over `ZMod 2`: `zmod2HyperbolicForm` and `zmod2AnisotropicForm` have
identical polar bilinear forms, yet are not isometric because their Arf invariants differ. -/
theorem not_nonempty_isometryEquiv_zmod2 :
    zmod2AnisotropicForm.polarBilin = zmod2HyperbolicForm.polarBilin ∧
      ¬ Nonempty (zmod2HyperbolicForm.IsometryEquiv zmod2AnisotropicForm) := by
  refine ⟨polarBilin_zmod2AnisotropicForm_eq, fun ⟨φ⟩ ↦ ?_⟩
  have heq := arfInvariant_eq_of_isometryEquiv
    hasSymplecticPolarBasis_zmod2HyperbolicForm hasSymplecticPolarBasis_zmod2AnisotropicForm φ
  rw [arfInvariant_zmod2HyperbolicForm] at heq
  exact arfInvariant_zmod2AnisotropicForm_ne_zero heq.symm

end ZMod2Separation

end QuadraticForm

/-! ### 3. Dickson orientation character and reflections -/

namespace CliffordAlgebra

section DicksonCharTwo

variable {R M : Type*} [CommRing R] [IsDomain R] [CharP R 2] [AddCommGroup M] [Module R M]
  {Q : QuadraticForm R M}

/-- Unconditional Dickson orientation homomorphism `orthogonalGroup Q →* Multiplicative (ZMod 2)`
over any integral domain `R` of characteristic `2` (in particular, any field `K` of characteristic
`2`) on a quadratic space with symplectic polar basis (`0 < m`). -/
noncomputable def dicksonHom {m : ℕ} (hm : 0 < m)
    (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) :
    TauCeti.QuadraticMap.orthogonalGroup Q →* Multiplicative (ZMod 2) :=
  dicksonHomOfCenter hm b hb
    (by
      have h4 : (4 : R) = 0 := by
        rw [show (4 : R) = 2 * 2 by ring, CharTwo.two_eq_zero, zero_mul]
      rw [h4, zero_mul, sub_zero]; exact one_ne_zero)
    (center_even_eq_adjoin_casimirArf_of_charTwo hm b hb)

/-- `dicksonHom hm b hb g = 1` iff `g` acts trivially on `casimirArf`. -/
theorem dicksonHom_eq_one_iff {m : ℕ} (hm : 0 < m)
    (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)))
    (g : TauCeti.QuadraticMap.orthogonalGroup Q) :
    dicksonHom hm b hb g = 1 ↔
      evenEquivOfIsometry (TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q g)
        (casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) =
      casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) :=
  dicksonHomOfCenter_eq_one_iff hm b hb _ _ g

/-- Unconditionally over any characteristic-`2` domain, every orthogonal reflection
`reflectionOrthogonal Q u` (`Q(u) ∈ Rˣ`) maps to `Multiplicative.ofAdd 1` under `dicksonHom`. -/
@[simp, grind =]
theorem dicksonHom_reflectionOrthogonal {m : ℕ} (hm : 0 < m)
    (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)))
    (u : M) [Invertible (Q u)] :
    dicksonHom hm b hb (TauCeti.QuadraticMap.reflectionOrthogonal Q u) =
      Multiplicative.ofAdd 1 :=
  dicksonHomOfCenter_reflectionOrthogonal hm b hb _ _ u

end DicksonCharTwo

section ZMod2DicksonWitness

/-- Explicit characteristic-`2` reflection witness on `Fin 2 → ZMod 2` for `Q_0(x) = x 0 * x 1`:
the reflection `τ_{![1, 1]}` has orthogonal determinant `1` while `dicksonHom` evaluates to the
nontrivial element `Multiplicative.ofAdd 1 ≠ 1`. -/
theorem zmod2HyperbolicReflection_det_one_and_dicksonHom :
    let _ : Invertible (QuadraticForm.zmod2HyperbolicForm ![1, 1]) := ⟨1, by decide, by decide⟩
    let τ := TauCeti.QuadraticMap.reflectionOrthogonal QuadraticForm.zmod2HyperbolicForm ![1, 1]
    QuadraticMap.orthogonalDet QuadraticForm.zmod2HyperbolicForm τ = 1 ∧
      dicksonHom Nat.one_pos QuadraticForm.zmod2Fin2Basis
        QuadraticForm.isSymplecticPolarFrame_zmod2HyperbolicForm τ = Multiplicative.ofAdd 1 ∧
      dicksonHom Nat.one_pos QuadraticForm.zmod2Fin2Basis
        QuadraticForm.isSymplecticPolarFrame_zmod2HyperbolicForm τ ≠ 1 := by
  let _ : Invertible (QuadraticForm.zmod2HyperbolicForm ![1, 1]) := ⟨1, by decide, by decide⟩
  refine ⟨?_, dicksonHom_reflectionOrthogonal _ _ _ _, ?_⟩
  · rw [QuadraticMap.orthogonalDet_reflectionOrthogonal]; decide
  · rw [dicksonHom_reflectionOrthogonal]; decide

end ZMod2DicksonWitness

end CliffordAlgebra
