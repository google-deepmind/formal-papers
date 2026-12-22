module

public import PaperLib.Combinatorics.Design.AffineBlocking.Defs
public import PaperLib.Combinatorics.Design.AffineBlocking.Jamison
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-!
# Multi-Fold Blocking Sets and the Blokhuis–Ball Planar Double Blocking Bound

This module defines `(t, d)`-fold blocking sets `PaperLib.AffineBlocking.IsMultiBlockingSet` in
finite-dimensional vector spaces over an arbitrary field `K` and proves the **Blokhuis–Ball
planar double blocking theorem** over `Fin 2 → ZMod p` for primes `p ≥ 3` under standard Lean
axioms: every `2`-fold line blocking set in `(ZMod p)^2` has cardinality at least `3 * p - 1`.

## Main definitions

- `PaperLib.AffineBlocking.IsMultiBlockingSet`: `(t, d)`-fold blocking sets in a
  finite-dimensional `K`-vector space `V`, meeting every codimension-`d` affine subspace in at
  least `t` points.

## Main results

- `PaperLib.AffineBlocking.isMultiBlockingSet_def`,
  `PaperLib.AffineBlocking.isMultiBlockingSet_iff`,
  `PaperLib.AffineBlocking.IsMultiBlockingSet.mono`,
  `PaperLib.AffineBlocking.isMultiBlockingSet_one_iff`,
  `PaperLib.AffineBlocking.isMultiBlockingSet_codim_one_fin_iff`: definitional and logical
  characterizations, subset monotonicity, equivalence with `IsBlockingSet K d` at `t = 1`, and
  coordinate hyperplane characterization at `d = 1` over `Fin n → K`.
- `PaperLib.AffineBlocking.doubleBlocking_card_ge`: the Blokhuis–Ball lower bound
  `3 * p - 1 ≤ B.card` for every `2`-fold line blocking set `B` in `Fin 2 → ZMod p` (`p` prime,
  `p ≥ 3`), proved via bivariate Rédei polynomials.
- `PaperLib.AffineBlocking.card_le_of_inter_line_le_sub_two`: complement `(p - 2)`-secant upper
  bound `S.card ≤ p ^ 2 - 3 * p + 1` in `Fin 2 → ZMod p` (`p ≥ 3`).
- `PaperLib.AffineBlocking.doubleBlocking_card_ge_fin_two_zmod_three`,
  `PaperLib.AffineBlocking.isMultiBlockingSet_univ_erase_zero_zmod_three`,
  `PaperLib.AffineBlocking.not_isBlockingSet_affineHyperplane_zmod_three`: sharpness of
  `3 * 3 - 1 = 8` via the punctured plane in `(ZMod 3)^2` and separation from `5`-element
  `1`-blocking sets.

## References

- A. Blokhuis, *On the size of a blocking set in PG(2, p)*, Combinatorica, 1994,
  `doi:10.1007/bf01305953`.
- S. Ball, *On Intersection Sets in Desarguesian Affine Spaces*, European J. Combin., 2000,
  `doi:10.1006/eujc.2000.0350`.
- T. Szőnyi, *Blocking Sets in Desarguesian Affine and Projective Planes*, Finite Fields Appl.,
  1997, `doi:10.1006/ffta.1996.0176`.
- A. A. Bruen, *Polynomial multiplicities over finite fields and intersection sets*, J. Combin.
  Theory Ser. A, 1992, `doi:10.1016/0097-3165(92)90035-s`.
- S. Ball, *Finite Geometry and Combinatorial Applications*, Cambridge Univ. Press, 2015,
  `doi:10.1017/cbo9781316257449`.
- J. W. P. Hirschfeld, *Projective Geometries over Finite Fields*, Oxford Univ. Press, 1998,
  `doi:10.1093/oso/9780198502951.001.0001`.
* Christian Elsholtz, Jakob Führer, Erik Füredi, Benedek Kovács, Péter Pál Pach, et al.,
  *Maximal line-free sets in $\mathbb{F}_p^n$*, arXiv:2310.03382 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open scoped Affine

namespace PaperLib.AffineBlocking

section MultiBlocking

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

variable (K) in
/-- For `t d : ℕ`, a finite subset `B : Finset V` of a finite-dimensional `K`-vector space `V` is
a `(t, d)`-fold blocking set if every codimension-`d` affine subspace of `V` meets `B` in at least
`t` points. -/
@[expose]
def IsMultiBlockingSet (t d : ℕ) (B : Finset V) : Prop :=
  ∀ L : AffineSubspace K V, IsCodimAffineSubspace K d L →
    t ≤ Set.ncard ((L : Set V) ∩ (B : Set V))

variable (K) in
/-- Definitional unfolding of `PaperLib.AffineBlocking.IsMultiBlockingSet`. -/
theorem isMultiBlockingSet_def (t d : ℕ) (B : Finset V) :
    IsMultiBlockingSet K t d B =
      (∀ L : AffineSubspace K V, IsCodimAffineSubspace K d L →
        t ≤ Set.ncard ((L : Set V) ∩ (B : Set V))) :=
  rfl

/-- Logical characterization of `PaperLib.AffineBlocking.IsMultiBlockingSet`. -/
@[grind =]
theorem isMultiBlockingSet_iff {t d : ℕ} {B : Finset V} :
    IsMultiBlockingSet K t d B ↔
      ∀ L : AffineSubspace K V, IsCodimAffineSubspace K d L →
        t ≤ Set.ncard ((L : Set V) ∩ (B : Set V)) :=
  Iff.rfl

/-- Monotonicity of `PaperLib.AffineBlocking.IsMultiBlockingSet` under subset inclusion. -/
theorem IsMultiBlockingSet.mono {t d : ℕ} {B₁ B₂ : Finset V}
    (h : IsMultiBlockingSet K t d B₁) (hsub : B₁ ⊆ B₂) :
    IsMultiBlockingSet K t d B₂ := by
  intro L hL
  refine (h L hL).trans (Set.ncard_le_ncard ?_ (B₂.finite_toSet.inter_of_right _))
  exact Set.inter_subset_inter_right _ (Finset.coe_subset.mpr hsub)

/-- A `1`-fold codimension-`d` blocking set is equivalently a `d`-blocking set. -/
theorem isMultiBlockingSet_one_iff {d : ℕ} {B : Finset V} :
    IsMultiBlockingSet K 1 d B ↔ IsBlockingSet K d (B : Set V) := by
  simp only [isMultiBlockingSet_iff, isBlockingSet_iff]
  refine forall₂_congr fun L _ ↦ ?_
  rw [Nat.succ_le_iff, Set.ncard_pos (B.finite_toSet.inter_of_right (L : Set V))]
  simp [Set.Nonempty, and_comm]

/-- On `Fin n → K`, a finite set `B` is a `(t, 1)`-fold blocking set if and only if every affine
hyperplane `affineHyperplane a c` with `a ≠ 0` meets `B` in at least `t` points. -/
theorem isMultiBlockingSet_codim_one_fin_iff [DecidableEq K] {n t : ℕ}
    {B : Finset (Fin n → K)} :
    IsMultiBlockingSet K t 1 B ↔
      ∀ a : Fin n → K, a ≠ 0 → ∀ c : K,
        t ≤ (B.filter fun x ↦ ∑ i, a i * x i = c).card := by
  have hncard : ∀ (a : Fin n → K) (c : K),
      Set.ncard ((affineHyperplane a c : Set (Fin n → K)) ∩ (B : Set (Fin n → K))) =
        (B.filter fun x ↦ ∑ i, a i * x i = c).card := fun a c ↦ by
    have hset : ((affineHyperplane a c : Set (Fin n → K)) ∩ (B : Set (Fin n → K))) =
        ((B.filter fun x ↦ ∑ i, a i * x i = c) : Set (Fin n → K)) := by
      ext x; simp [and_comm]
    rw [hset, Set.ncard_coe_finset]
  rw [isMultiBlockingSet_iff]
  constructor
  · intro hB a ha c
    rw [← hncard a c]
    exact hB (affineHyperplane a c) (isCodimAffineSubspace_one_affineHyperplane ha c)
  · intro h L hL
    obtain ⟨a, ha, c, rfl⟩ := isCodimAffineSubspace_one_iff_exists_affineHyperplane.mp hL
    rw [hncard a c]
    exact h a ha c

end MultiBlocking

section PlanarDoubleBlocking

private lemma monic_and_natDegree_X_pow_sub_X {p : ℕ} [Fact p.Prime] :
    ((Polynomial.X : Polynomial (ZMod p)) ^ p - Polynomial.X).Monic ∧
      ((Polynomial.X : Polynomial (ZMod p)) ^ p - Polynomial.X).natDegree = p := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  refine ⟨Polynomial.monic_X_pow_sub ?_, ?_⟩
  · rw [Polynomial.degree_X]
    exact WithBot.coe_lt_coe.mpr hp1
  · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
    exact hp1

private lemma prod_X_sub_C_zmod {p : ℕ} [Fact p.Prime] :
    (∏ r : ZMod p, (Polynomial.X - Polynomial.C r)) =
      (Polynomial.X : Polynomial (ZMod p)) ^ p - Polynomial.X := by
  let P : Polynomial (ZMod p) := ∏ r : ZMod p, (Polynomial.X - Polynomial.C r)
  let Q : Polynomial (ZMod p) := Polynomial.X ^ p - Polynomial.X
  have hdvd : P ∣ Q := by
    refine Finset.prod_dvd_of_coprime (fun r₁ _ r₂ _ hne ↦
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (sub_ne_zero.mpr hne))) fun r _ ↦ ?_
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    simp [Q, ZMod.pow_card]
  obtain ⟨R, hQR⟩ := hdvd
  have hPmonic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C r
  have hPdeg : P.natDegree = p := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C r]
    simp [ZMod.card]
  obtain ⟨hQmonic, hQdeg⟩ := monic_and_natDegree_X_pow_sub_X (p := p)
  have hR0 : R ≠ 0 := fun h0 ↦ by
    have hQ0 : Q = 0 := by rw [hQR, h0, mul_zero]
    exact hQmonic.ne_zero hQ0
  have hRmonic : R.Monic := by
    have hlc := congr_arg Polynomial.leadingCoeff hQR
    rw [hQmonic.leadingCoeff, Polynomial.leadingCoeff_mul, hPmonic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hRdeg : R.natDegree = 0 := by
    have hd := Polynomial.natDegree_mul hPmonic.ne_zero hR0
    rw [← hQR, hQdeg, hPdeg] at hd; omega
  rw [Polynomial.eq_one_of_monic_natDegree_zero hRmonic hRdeg, mul_one] at hQR
  exact hQR.symm

private lemma coeff_two_mul_sub_one_of_fiber_ge_two {α : Type*} {p : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) {s : Finset α} (hcard : s.card = 3 * p - 2) {g : α → ZMod p}
    (hfiber : ∀ c : ZMod p, 2 ≤ (s.filter fun b ↦ g b = c).card) :
    (∏ b ∈ s, (Polynomial.X + Polynomial.C (g b))).coeff (2 * p - 1) = -2 := by
  classical
  let G : Polynomial (ZMod p) := ∏ b ∈ s, (Polynomial.X + Polynomial.C (g b))
  let F : Polynomial (ZMod p) := Polynomial.X ^ p - Polynomial.X
  have hdvd : F ^ 2 ∣ G := by
    have hprod_sq : F ^ 2 = ∏ r : ZMod p, (Polynomial.X - Polynomial.C r) ^ 2 := by
      change (Polynomial.X ^ p - Polynomial.X) ^ 2 = _
      rw [← prod_X_sub_C_zmod, Finset.prod_pow]
    rw [hprod_sq]
    refine Finset.prod_dvd_of_coprime (fun r₁ _ r₂ _ hne ↦
      (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (Ne.isUnit (sub_ne_zero.mpr hne))).pow) fun r _ ↦ ?_
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq (hfiber (-r))
    have ht_prod : (∏ b ∈ t, (Polynomial.X + Polynomial.C (g b))) =
        (Polynomial.X - Polynomial.C r) ^ 2 := by
      have hcongr : (∏ b ∈ t, (Polynomial.X + Polynomial.C (g b))) =
          ∏ _b ∈ t, (Polynomial.X - Polynomial.C r) :=
        Finset.prod_congr rfl fun b hb ↦ by
          simp [(Finset.mem_filter.mp (ht_sub hb)).2, sub_eq_add_neg]
      rw [hcongr, Finset.prod_const, ht_card]
    rw [← ht_prod]
    exact Finset.prod_dvd_prod_of_subset t s _ (ht_sub.trans (Finset.filter_subset _ s))
  obtain ⟨Q, hGQ⟩ := hdvd
  have hGmonic : G.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun b _ ↦ Polynomial.monic_X_add_C (g b)
  have hGdeg : G.natDegree = 3 * p - 2 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun b _ ↦ Polynomial.monic_X_add_C (g b)]
    simp [hcard]
  obtain ⟨hFmonic, hFdeg⟩ := monic_and_natDegree_X_pow_sub_X (p := p)
  have hF2monic : (F ^ 2).Monic := hFmonic.pow 2
  have hF2deg : (F ^ 2).natDegree = 2 * p := by rw [hFmonic.natDegree_pow, hFdeg]
  have hQ0 : Q ≠ 0 := fun h0 ↦ hGmonic.ne_zero (by rw [hGQ, h0, mul_zero])
  have hQmonic : Q.Monic := by
    have hlc := congr_arg Polynomial.leadingCoeff hGQ
    rw [hGmonic.leadingCoeff, Polynomial.leadingCoeff_mul, hF2monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hQdeg : Q.natDegree = p - 2 := by
    have hd := Polynomial.natDegree_mul hF2monic.ne_zero hQ0
    rw [← hGQ, hGdeg, hF2deg] at hd; omega
  have hexp : F ^ 2 * Q =
      Polynomial.X ^ (2 * p) * Q - Polynomial.C 2 * (Polynomial.X ^ (p + 1) * Q) +
        Polynomial.X ^ 2 * Q := by simp only [F, map_ofNat]; ring
  change G.coeff (2 * p - 1) = -2
  rw [hGQ, hexp]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul']
  have hQlead : Q.coeff (p - 2) = 1 := by rw [← hQdeg]; exact hQmonic.leadingCoeff
  have hQhi : Q.coeff (2 * p - 1 - 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have h1 : ¬ (2 * p ≤ 2 * p - 1) := by omega
  have h2 : p + 1 ≤ 2 * p - 1 := by omega
  have h2_eq : 2 * p - 1 - (p + 1) = p - 2 := by omega
  have h3 : 2 ≤ 2 * p - 1 := by omega
  simp [h1, h2, h2_eq, h3, hQlead, hQhi]

private noncomputable def redeiBivar {α R : Type*} [CommRing R] (a₁ a₀ : α → R)
    (s : Finset α) : Polynomial (Polynomial R) :=
  ∏ b ∈ s,
    (Polynomial.X + Polynomial.C (Polynomial.C (a₁ b) * Polynomial.X + Polynomial.C (a₀ b)))

private lemma coeff_linear_mul_succ {R : Type*} [CommRing R] (r₁ r₀ : R) (P : Polynomial R)
    (m : ℕ) :
    ((Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀) * P).coeff (m + 1) =
      r₁ * P.coeff m + r₀ * P.coeff (m + 1) := by
  rw [add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]

private lemma redeiBivar_eval_coeff {α R : Type*} [CommRing R] (a₁ a₀ : α → R)
    (s : Finset α) (k : ℕ) (m : R) :
    ((redeiBivar a₁ a₀ s).coeff k).eval m =
      (∏ b ∈ s, (Polynomial.X + Polynomial.C (a₁ b * m + a₀ b))).coeff k := by
  let φ : Polynomial R →+* R := Polynomial.evalRingHom m
  have hmap : Polynomial.map φ (redeiBivar a₁ a₀ s) =
      ∏ b ∈ s, (Polynomial.X + Polynomial.C (a₁ b * m + a₀ b)) := by
    simp [redeiBivar, φ, Polynomial.map_prod]
  simpa [φ] using (Polynomial.coeff_map φ k (p := redeiBivar a₁ a₀ s)).symm.trans
    (congr_arg (fun P ↦ P.coeff k) hmap)

private lemma coeff_X_add_C_mul_zero {A : Type*} [Semiring A] (w : A) (F : Polynomial A) :
    ((Polynomial.X + Polynomial.C w) * F).coeff 0 = w * F.coeff 0 := by
  rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, zero_add,
    Polynomial.coeff_C_mul]

private lemma coeff_X_add_C_mul_succ {A : Type*} [Semiring A] (w : A) (F : Polynomial A) (j : ℕ) :
    ((Polynomial.X + Polynomial.C w) * F).coeff (j + 1) = F.coeff j + w * F.coeff (j + 1) := by
  rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]

private lemma redeiBivar_coeff_props {α R : Type*} [CommRing R] (a₁ a₀ : α → R)
    (s : Finset α) :
    (∀ k, s.card < k → (redeiBivar a₁ a₀ s).coeff k = 0) ∧
    (∀ k ≤ s.card, ∀ d, s.card - k < d → ((redeiBivar a₁ a₀ s).coeff k).coeff d = 0) ∧
    (∀ k ≤ s.card, ((redeiBivar a₁ a₀ s).coeff k).coeff (s.card - k) =
      (∏ b ∈ s, (Polynomial.X + Polynomial.C (a₁ b))).coeff k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun k hk ↦ ?_, fun k hk d hd ↦ ?_, fun k hk ↦ ?_⟩
    · simp only [Finset.card_empty] at hk
      simp [redeiBivar, Polynomial.coeff_one, Nat.ne_of_gt hk]
    · obtain rfl : k = 0 := by simpa using hk
      simp only [Finset.card_empty, Nat.sub_zero] at hd
      simp [redeiBivar, Polynomial.coeff_one, Nat.ne_of_gt hd]
    · obtain rfl : k = 0 := by simpa using hk
      simp [redeiBivar]
  | @insert a t ha ih =>
    obtain ⟨ih_hi, ih_deg, ih_lead⟩ := ih
    have hcard : (insert a t).card = t.card + 1 := Finset.card_insert_of_notMem ha
    have hrec : redeiBivar a₁ a₀ (insert a t) =
        (Polynomial.X +
          Polynomial.C (Polynomial.C (a₁ a) * Polynomial.X + Polynomial.C (a₀ a))) *
            redeiBivar a₁ a₀ t := by simp [redeiBivar, Finset.prod_insert ha]
    have hHrec : (∏ b ∈ insert a t, (Polynomial.X + Polynomial.C (a₁ b))) =
        (Polynomial.X + Polynomial.C (a₁ a)) *
          ∏ b ∈ t, (Polynomial.X + Polynomial.C (a₁ b)) := Finset.prod_insert ha
    have hH_hi : ∀ k, t.card < k →
        (∏ b ∈ t, (Polynomial.X + Polynomial.C (a₁ b))).coeff k = 0 := fun k hk ↦ by
      refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hk)
      refine (Polynomial.natDegree_prod_le t _).trans ?_
      have hle1 : ∀ b ∈ t, (Polynomial.X + Polynomial.C (a₁ b)).natDegree ≤ 1 := fun b _ ↦
        (Polynomial.natDegree_add_le _ _).trans
          (max_le Polynomial.natDegree_X_le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1))
      simpa using Finset.sum_le_card_nsmul t _ 1 hle1
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      rw [hcard] at hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [hrec, coeff_X_add_C_mul_succ, ih_hi j (by omega), ih_hi (j + 1) (by omega),
        mul_zero, add_zero]
    · intro k hk d hd
      rw [hcard] at hk hd
      rcases k with _ | j
      · obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
        rw [hrec, coeff_X_add_C_mul_zero, coeff_linear_mul_succ,
          ih_deg 0 (Nat.zero_le _) m (by omega), ih_deg 0 (Nat.zero_le _) (m + 1) (by omega),
          mul_zero, mul_zero, add_zero]
      · rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hk) with rfl | hj
        · rw [hrec, coeff_X_add_C_mul_succ, ih_hi (t.card + 1) (by omega), mul_zero, add_zero]
          exact ih_deg t.card le_rfl d (by omega)
        · obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
          rw [hrec, coeff_X_add_C_mul_succ, Polynomial.coeff_add, coeff_linear_mul_succ,
            ih_deg j (le_of_lt hj) (m + 1) (by omega), ih_deg (j + 1) hj m (by omega),
            ih_deg (j + 1) hj (m + 1) (by omega), mul_zero, mul_zero, add_zero, add_zero]
    · intro k hk
      rw [hcard] at hk ⊢
      rcases k with _ | j
      · simp only [Nat.sub_zero]
        have hl0 := ih_lead 0 (Nat.zero_le _)
        simp only [Nat.sub_zero] at hl0
        rw [hrec, coeff_X_add_C_mul_zero, coeff_linear_mul_succ, hl0,
          ih_deg 0 (Nat.zero_le _) (t.card + 1) (by omega), mul_zero, add_zero, hHrec,
          coeff_X_add_C_mul_zero]
      · simp only [Nat.succ_sub_succ_eq_sub]
        rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hk) with rfl | hj
        · simp only [Nat.sub_self]
          rw [hrec, coeff_X_add_C_mul_succ, ih_hi (t.card + 1) (by omega), mul_zero, add_zero,
            hHrec, coeff_X_add_C_mul_succ, hH_hi (t.card + 1) (by omega), mul_zero, add_zero]
          simpa using ih_lead t.card le_rfl
        · have hsub : t.card - j = (t.card - (j + 1)) + 1 := by omega
          rw [hsub, hrec, coeff_X_add_C_mul_succ, Polynomial.coeff_add, coeff_linear_mul_succ,
            ih_deg (j + 1) hj (t.card - (j + 1) + 1) (by omega), ← hsub,
            ih_lead j (le_of_lt hj), ih_lead (j + 1) hj, mul_zero, add_zero, hHrec,
            coeff_X_add_C_mul_succ]

/-- **Blokhuis–Ball planar double blocking theorem**: for any prime `p ≥ 3`, every finite
`(2, 1)`-fold blocking set `B : Finset (Fin 2 → ZMod p)` satisfies `3 * p - 1 ≤ B.card`. -/
theorem doubleBlocking_card_ge {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {B : Finset (Fin 2 → ZMod p)} (hB : IsMultiBlockingSet (ZMod p) 2 1 B) :
    3 * p - 1 ≤ B.card := by
  by_contra! hlt
  have hp2 : 3 * p ≤ p ^ 2 := by nlinarith
  have hle_univ : 3 * p - 2 ≤ Fintype.card (Fin 2 → ZMod p) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; omega
  obtain ⟨B', hBB', hB'card⟩ :=
    Finset.exists_superset_card_eq (s := B) (n := 3 * p - 2) (by omega) hle_univ
  have hB' := isMultiBlockingSet_codim_one_fin_iff.mp (hB.mono hBB')
  have hcoeff1 : (∏ b ∈ B', (Polynomial.X + Polynomial.C (b 0))).coeff (2 * p - 1) = -2 := by
    refine coeff_two_mul_sub_one_of_fiber_ge_two hp hB'card fun c ↦ ?_
    have ha : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := fun h0 ↦ by simpa using congr_fun h0 0
    have hfilt : (B'.filter fun b : Fin 2 → ZMod p ↦ b 0 = c) =
        B'.filter fun b ↦ ∑ i : Fin 2, (![1, 0] : Fin 2 → ZMod p) i * b i = c := by
      ext b; simp [Fin.sum_univ_two]
    rw [hfilt]; exact hB' ![1, 0] ha c
  have hcoeff_m : ∀ m : ZMod p,
      (∏ b ∈ B', (Polynomial.X + Polynomial.C (b 0 * m + -b 1))).coeff (2 * p - 1) = -2 :=
    fun m ↦ by
      refine coeff_two_mul_sub_one_of_fiber_ge_two hp hB'card fun c ↦ ?_
      have ha : (![m, -1] : Fin 2 → ZMod p) ≠ 0 := fun h0 ↦ by simpa using congr_fun h0 1
      have hfilt : (B'.filter fun b : Fin 2 → ZMod p ↦ b 0 * m + -b 1 = c) =
          B'.filter fun b ↦ ∑ i : Fin 2, (![m, -1] : Fin 2 → ZMod p) i * b i = c := by
        ext b
        simp only [Fin.sum_univ_two, Finset.mem_filter, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact and_congr_right' ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
      rw [hfilt]; exact hB' ![m, -1] ha c
  let P : Polynomial (ZMod p) :=
    (redeiBivar (fun b : Fin 2 → ZMod p ↦ b 0) (fun b ↦ -b 1) B').coeff (2 * p - 1)
  obtain ⟨-, hdeg_raw, hlead_raw⟩ :=
    redeiBivar_coeff_props (fun b : Fin 2 → ZMod p ↦ b 0) (fun b ↦ -b 1) B'
  have hk_le : 2 * p - 1 ≤ B'.card := by omega
  have hPdeg : P.natDegree ≤ p - 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦
      hdeg_raw (2 * p - 1) hk_le d (by omega)
  have hPlead : P.coeff (p - 1) = -2 := by
    have hl := hlead_raw (2 * p - 1) hk_le
    rwa [show B'.card - (2 * p - 1) = p - 1 by omega, hcoeff1] at hl
  have hPeval : ∀ m : ZMod p, P.eval m = -2 := fun m ↦ by
    simpa [P] using
      (redeiBivar_eval_coeff (fun b : Fin 2 → ZMod p ↦ b 0) (fun b ↦ -b 1) B'
        (2 * p - 1) m).trans (hcoeff_m m)
  have hQdeg : (P - Polynomial.C (-2)).natDegree < Fintype.card (ZMod p) := by
    rw [ZMod.card]
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) ?_
    simp only [Polynomial.natDegree_C]; omega
  have hQ0 : P - Polynomial.C (-2) = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (P - Polynomial.C (-2))
      Function.injective_id (fun m ↦ by simp [hPeval m]) hQdeg
  have hcoeff_eq : P.coeff (p - 1) = 0 := by
    rw [sub_eq_zero.mp hQ0, Polynomial.coeff_C_of_ne_zero (by omega : p - 1 ≠ 0)]
  have h20 : (2 : ZMod p) = 0 := neg_eq_zero.mp (hPlead.symm.trans hcoeff_eq)
  have hp_le : p ≤ 2 :=
    Nat.le_of_dvd (by positivity) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20))
  omega

private lemma ncard_line_fin_two_zmod {p : ℕ} [Fact p.Prime]
    {L : AffineSubspace (ZMod p) (Fin 2 → ZMod p)} (hL : IsAffineLine (ZMod p) L) :
    Set.ncard (L : Set (Fin 2 → ZMod p)) = p := by
  obtain ⟨p₀, hp₀⟩ := hL.nonempty
  let e : L.direction ≃ (L : Set (Fin 2 → ZMod p)) :=
    { toFun := fun v ↦
        ⟨(v : Fin 2 → ZMod p) +ᵥ p₀, AffineSubspace.vadd_mem_of_mem_direction v.property hp₀⟩
      invFun := fun q ↦
        ⟨(q : Fin 2 → ZMod p) -ᵥ p₀, AffineSubspace.vsub_mem_direction q.property hp₀⟩
      left_inv := fun v ↦ Subtype.ext (vadd_vsub (v : Fin 2 → ZMod p) p₀)
      right_inv := fun q ↦ Subtype.ext (vsub_vadd (q : Fin 2 → ZMod p) p₀) }
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e,
    Module.natCard_eq_pow_finrank (K := ZMod p), hL.finrank_direction, pow_one, Nat.card_zmod]

/-- Over `ZMod p` for prime `p ≥ 3`, every subset `S : Finset (Fin 2 → ZMod p)` meeting every
affine line in at most `p - 2` points satisfies `S.card ≤ p ^ 2 - 3 * p + 1`. -/
theorem card_le_of_inter_line_le_sub_two {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {S : Finset (Fin 2 → ZMod p)}
    (hS : ∀ L : AffineSubspace (ZMod p) (Fin 2 → ZMod p), IsAffineLine (ZMod p) L →
      Set.ncard ((L : Set (Fin 2 → ZMod p)) ∩ (S : Set (Fin 2 → ZMod p))) ≤ p - 2) :
    S.card ≤ p ^ 2 - 3 * p + 1 := by
  have hB : IsMultiBlockingSet (ZMod p) 2 1 Sᶜ := fun L hL ↦ by
    have hline : IsAffineLine (ZMod p) L :=
      isCodimAffineSubspace_one_fin_two_iff_isAffineLine.mp hL
    let sL : Set (Fin 2 → ZMod p) := L
    let sS : Set (Fin 2 → ZMod p) := S
    let sSc : Set (Fin 2 → ZMod p) := (Sᶜ : Finset (Fin 2 → ZMod p))
    have hcoe : sSc = sSᶜ := Finset.coe_compl S
    have hunion : (sL ∩ sS) ∪ (sL ∩ sSc) = sL := by
      rw [hcoe, ← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
    have hdisj : Disjoint (sL ∩ sS) (sL ∩ sSc) := by
      rw [hcoe]; exact Disjoint.inter_left' _ (Disjoint.inter_right' _ disjoint_compl_right)
    have hadd := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    rw [hunion, ncard_line_fin_two_zmod hline] at hadd
    have hle : Set.ncard (sL ∩ sS) ≤ p - 2 := hS L hline
    change 2 ≤ Set.ncard (sL ∩ sSc)
    omega
  have hge := doubleBlocking_card_ge hp hB
  have htot : S.card + Sᶜ.card = p ^ 2 := by
    rw [Finset.card_add_card_compl, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hp2 : 3 * p ≤ p ^ 2 := by nlinarith
  omega

/-- Specializing `PaperLib.AffineBlocking.doubleBlocking_card_ge` to `p = 3` gives `8 ≤ B.card`. -/
theorem doubleBlocking_card_ge_fin_two_zmod_three {B : Finset (Fin 2 → ZMod 3)}
    (hB : IsMultiBlockingSet (ZMod 3) 2 1 B) : 8 ≤ B.card :=
  doubleBlocking_card_ge (p := 3) (by decide) hB

/-- Non-vacuity and sharpness at `p = 3`: the punctured plane
`(Finset.univ.erase 0) : Finset (Fin 2 → ZMod 3)` has exact cardinality `8 = 3 * 3 - 1` and is a
`(2, 1)`-fold blocking set. -/
theorem isMultiBlockingSet_univ_erase_zero_zmod_three :
    IsMultiBlockingSet (ZMod 3) 2 1 ((Finset.univ : Finset (Fin 2 → ZMod 3)).erase 0) ∧
      ((Finset.univ : Finset (Fin 2 → ZMod 3)).erase 0).card = 8 := by
  refine ⟨isMultiBlockingSet_codim_one_fin_iff.mpr fun a ha c ↦ ?_, by decide⟩
  have hline : IsAffineLine (ZMod 3) (affineHyperplane a c) :=
    isCodimAffineSubspace_one_fin_two_iff_isAffineLine.mp
      (isCodimAffineSubspace_one_affineHyperplane ha c)
  have hcard3 : ((Finset.univ : Finset (Fin 2 → ZMod 3)).filter
      fun x ↦ ∑ i : Fin 2, a i * x i = c).card = 3 := by
    have hset : (((Finset.univ : Finset (Fin 2 → ZMod 3)).filter
        fun x ↦ ∑ i : Fin 2, a i * x i = c) : Set (Fin 2 → ZMod 3)) =
          (affineHyperplane a c : Set _) := by ext x; simp
    rw [← Set.ncard_coe_finset, hset]
    exact ncard_line_fin_two_zmod hline
  rw [Finset.filter_erase (fun x : Fin 2 → ZMod 3 ↦ ∑ i : Fin 2, a i * x i = c) 0 Finset.univ]
  by_cases h0 : (0 : Fin 2 → ZMod 3) ∈ (Finset.univ : Finset (Fin 2 → ZMod 3)).filter
      fun x ↦ ∑ i : Fin 2, a i * x i = c
  · have heq := Finset.card_erase_add_one h0; omega
  · rw [Finset.erase_eq_of_notMem h0]; omega

/-- Separation witness over `ZMod 3`: a single coordinate line in `Fin 2 → ZMod 3` fails
`IsBlockingSet (ZMod 3) 1`, the coordinate axes `coordAxesFinset 2 (ZMod 3)` form a `1`-blocking
set of cardinality `5`, and no `5`-element set can satisfy `IsMultiBlockingSet (ZMod 3) 2 1`. -/
theorem not_isBlockingSet_affineHyperplane_zmod_three :
    ¬ IsBlockingSet (ZMod 3) 1
        (affineHyperplane (![1, 0] : Fin 2 → ZMod 3) 0 : Set (Fin 2 → ZMod 3)) ∧
      IsBlockingSet (ZMod 3) 1 (coordAxesFinset 2 (ZMod 3) : Set (Fin 2 → ZMod 3)) ∧
      (coordAxesFinset 2 (ZMod 3)).card = 5 ∧
      ∀ B : Finset (Fin 2 → ZMod 3), B.card = 5 →
        ¬ IsMultiBlockingSet (ZMod 3) 2 1 B := by
  refine ⟨fun h ↦ ?_, isBlockingSet_one_coordAxesFinset 2 (ZMod 3), ?_, fun B hcard h2 ↦ ?_⟩
  · have ha : (![1, 0] : Fin 2 → ZMod 3) ≠ 0 := by decide
    obtain ⟨x, hx0, hx1⟩ := isBlockingSet_one_fin_iff.mp h ![1, 0] ha 1
    rw [SetLike.mem_coe, mem_affineHyperplane_iff] at hx0
    exact zero_ne_one (hx0.symm.trans hx1)
  · simp [card_coordAxesFinset, ZMod.card]
  · have hge := doubleBlocking_card_ge_fin_two_zmod_three h2
    omega

end PlanarDoubleBlocking

end PaperLib.AffineBlocking

end
