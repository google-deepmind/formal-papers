module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure

import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector

/-!
# Klee's Dehn–Sommerville Reciprocity and Eulerian Sphere Witnesses

Coface Euler sums, Klee's polynomial and coefficient Dehn–Sommerville reciprocity equations for
Eulerian sphere complexes, simplex boundary `h`-vectors, the two-edge path `twoEdgePath`, and
`[Nontrivial]` separation witnesses for `IsEulerianSphere`.

## Main declarations

- `PreAbstractSimplicialComplex.coeff_sum_augFaceCount_X_sub_one_pow`,
  `PreAbstractSimplicialComplex.sum_cofaces_neg_one_pow_eq_one_sub_eulerChar_link`,
  `PreAbstractSimplicialComplex.sum_cofaces_neg_one_pow_eq_neg_reducedEulerChar_link`,
  `PreAbstractSimplicialComplex.IsEulerianSphere.hPolynomial_eq_sum_X_sub_one_pow`,
  `PreAbstractSimplicialComplex.IsEulerianSphere.hNumber_sub_eq`.
- `PreAbstractSimplicialComplex.eulerChar_simplexBoundary`,
  `PreAbstractSimplicialComplex.isEulerianSphere_simplexBoundary`,
  `PreAbstractSimplicialComplex.hPolynomial_simplexBoundary`,
  `PreAbstractSimplicialComplex.hNumber_simplexBoundary`.
- `PreAbstractSimplicialComplex.twoEdgePath`, `PreAbstractSimplicialComplex.isPure_twoEdgePath`,
  `PreAbstractSimplicialComplex.not_isEulerianSphere_twoEdgePath`,
  `PreAbstractSimplicialComplex.exists_isEulerianSphere_fin_three`,
  `PreAbstractSimplicialComplex.exists_not_isEulerianSphere_fin_three`.

## References

* Jan Dymara, *Old recurrence formulae for growth series of Coxeter groups*, arXiv:2012.10808
  (2020) (source licensed under CC BY 4.0).
-/

public section

namespace PreAbstractSimplicialComplex

/-! ### 1. Klee's Dehn–Sommerville reciprocity theorem -/

section DehnSommerville

variable {ι : Type*}

private theorem mem_faces_iff {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} :
    σ ∈ K.faces ↔ σ ∈ K := Iff.rfl

private theorem coeff_X_sub_one_pow (n m : ℕ) :
    ((Polynomial.X - 1 : Polynomial ℤ) ^ n).coeff m =
      if m ≤ n then (-1 : ℤ) ^ (n - m) * (n.choose m : ℤ) else 0 := by
  rw [show (Polynomial.X - 1 : Polynomial ℤ) = Polynomial.X + Polynomial.C (-1) by
    simp [sub_eq_add_neg], (Commute.all (Polynomial.X : Polynomial ℤ) (Polynomial.C (-1))).add_pow,
    Polynomial.finsetSum_coeff]
  have hterm (j : ℕ) :
      ((Polynomial.X : Polynomial ℤ) ^ j * Polynomial.C (-1) ^ (n - j) *
        (n.choose j : Polynomial ℤ)).coeff m =
        if m = j then (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) else 0 := by
    rw [← map_pow, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C,
      Polynomial.coeff_X_pow]
    split_ifs <;> ring
  simp_rw [hterm]
  by_cases hm : m ≤ n
  · rw [ite_eq_left hm, Finset.sum_eq_single m]
    · simp
    · exact fun _ _ hjm ↦ ite_eq_right hjm.symm
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hmem
  · rw [ite_eq_right hm]
    exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right (by have := Finset.mem_range.mp hj; omega)

/-- Reciprocal identity `[X^k] ∑_{j = 0}^d \tilde{f}_j(K) (X - 1)^{d - j} = h_{d - k}(K, d)`. -/
theorem coeff_sum_augFaceCount_X_sub_one_pow {K : PreAbstractSimplicialComplex ι} {d k : ℕ}
    (hk : k ≤ d) :
    (∑ j ∈ Finset.range (d + 1),
      Polynomial.C (K.augFaceCount j : ℤ) * (Polynomial.X - 1) ^ (d - j)).coeff k =
      K.hNumber d (d - k) := by
  rw [Polynomial.finsetSum_coeff, hNumber_eq_sum (Nat.sub_le d k),
    ← Finset.sum_subset (Finset.range_mono (by omega : d - k + 1 ≤ d + 1))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjdk : j ≤ d - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hkdj : k ≤ d - j := by omega
    rw [Polynomial.coeff_C_mul, coeff_X_sub_one_pow, ite_eq_left hkdj,
      ← Nat.choose_symm hkdj, show d - j - k = d - k - j by omega]; ring
  · intro j hj hnot
    have := Finset.mem_range.mp hj
    have : ¬ j ≤ d - k := fun h ↦ hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    rw [Polynomial.coeff_C_mul, coeff_X_sub_one_pow, ite_eq_right (by omega), mul_zero]

/-- Coface Euler sum: `∑_{τ ∈ K ∪ {∅},\, σ ⊆ τ} (-1)^{|τ| - |σ|} = 1 - χ(\mathrm{lk}_K(σ))`. -/
theorem sum_cofaces_neg_one_pow_eq_one_sub_eulerChar_link [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {σ : Finset ι}
    (hK : K.faces.Finite) (hσ : σ = ∅ ∨ σ ∈ K) :
    ∑ τ ∈ (insert ∅ hK.toFinset).filter (σ ⊆ ·), (-1 : ℤ) ^ (τ.card - σ.card) =
      1 - (link K σ).eulerChar := by
  let F := (insert ∅ hK.toFinset).filter (σ ⊆ ·)
  have hσF : σ ∈ F := Finset.mem_filter.mpr ⟨hσ.elim (fun h ↦ h ▸ Finset.mem_insert_self _ _)
    (fun h ↦ Finset.mem_insert_of_mem (hK.mem_toFinset.mpr h)), Finset.Subset.rfl⟩
  have hlkFin : (link K σ).faces.Finite := hK.subset link_le
  have hsplit := (Finset.add_sum_erase F (fun τ ↦ (-1 : ℤ) ^ (τ.card - σ.card)) hσF).symm
  rw [Nat.sub_self, pow_zero] at hsplit
  change ∑ τ ∈ F, (-1 : ℤ) ^ (τ.card - σ.card) = 1 - (link K σ).eulerChar
  rw [hsplit, eulerChar_eq_sum_toFinset hlkFin]
  have hbij : ∑ τ ∈ F.erase σ, (-1 : ℤ) ^ (τ.card - σ.card) =
      ∑ ρ ∈ hlkFin.toFinset, -((-1 : ℤ) ^ (ρ.card + 1)) := by
    refine Finset.sum_bij (fun τ _ ↦ τ \ σ) ?_ ?_ ?_ ?_
    · intro τ hτ
      obtain ⟨hτne, hτF⟩ := Finset.mem_erase.mp hτ
      obtain ⟨hτins, hστ⟩ := Finset.mem_filter.mp hτF
      have hτK : τ ∈ K := (Finset.mem_insert.mp hτins).elim
        (fun h0 ↦ absurd (h0.trans (Finset.subset_empty.mp (h0 ▸ hστ)).symm) hτne)
        hK.mem_toFinset.mp
      exact hlkFin.mem_toFinset.mpr (mem_link_nonempty.mpr
        ⟨Finset.sdiff_nonempty.mpr fun hsub ↦ hτne (Finset.Subset.antisymm hsub hστ),
          Finset.sdiff_disjoint, by rwa [Finset.sdiff_union_of_subset hστ]⟩)
    · intro τ₁ hτ₁ τ₂ hτ₂ heq
      rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp (Finset.mem_erase.mp hτ₁).2).2, heq,
        Finset.sdiff_union_of_subset (Finset.mem_filter.mp (Finset.mem_erase.mp hτ₂).2).2]
    · intro ρ hρ
      obtain ⟨⟨x, hx⟩, hdis, hρσ⟩ := mem_link_nonempty.mp (hlkFin.mem_toFinset.mp hρ)
      refine ⟨ρ ∪ σ, Finset.mem_erase.mpr ⟨fun heq ↦ Finset.disjoint_left.mp hdis hx
        (heq ▸ Finset.mem_union_left σ hx), Finset.mem_filter.mpr
          ⟨Finset.mem_insert_of_mem (hK.mem_toFinset.mpr hρσ), Finset.subset_union_right⟩⟩,
        Finset.union_sdiff_cancel_right hdis⟩
    · intro τ hτ
      rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp (Finset.mem_erase.mp hτ).2).2, pow_succ]
      ring
  rw [hbij, Finset.sum_neg_distrib]; ring

/-- Coface Euler sum in reduced form:
`∑_{τ ∈ K ∪ {∅},\, σ ⊆ τ} (-1)^{|τ| - |σ|} = -\tilde{χ}(\mathrm{lk}_K(σ))`. -/
theorem sum_cofaces_neg_one_pow_eq_neg_reducedEulerChar_link [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {σ : Finset ι}
    (hK : K.faces.Finite) (hσ : σ = ∅ ∨ σ ∈ K) :
    ∑ τ ∈ (insert ∅ hK.toFinset).filter (σ ⊆ ·), (-1 : ℤ) ^ (τ.card - σ.card) =
      -(link K σ).reducedEulerChar := by
  rw [sum_cofaces_neg_one_pow_eq_one_sub_eulerChar_link hK hσ, reducedEulerChar_def]; ring

private theorem sum_powerset_X_mul_one_sub_X (τ : Finset ι) :
    ∑ σ ∈ τ.powerset,
        (Polynomial.X : Polynomial ℤ) ^ σ.card * (1 - Polynomial.X) ^ (τ.card - σ.card) = 1 := by
  classical
  have hprod :=
    Finset.prod_add (fun _ ↦ (Polynomial.X : Polynomial ℤ)) (fun _ ↦ 1 - Polynomial.X) τ
  simp only [add_sub_cancel, Finset.prod_const_one, Finset.prod_const] at hprod
  refine (Finset.sum_congr rfl fun σ hσ ↦ ?_).trans hprod.symm
  rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hσ)]

private theorem neg_one_pow_sub_eq_mul {a b : ℕ} (hba : b ≤ a) :
    (-1 : ℤ) ^ (a - b) = (-1 : ℤ) ^ a * (-1 : ℤ) ^ b := by
  calc (-1 : ℤ) ^ (a - b) = (-1 : ℤ) ^ (a - b) * ((-1 : ℤ) * (-1 : ℤ)) ^ b := by norm_num
    _ = ((-1 : ℤ) ^ (a - b) * (-1 : ℤ) ^ b) * (-1 : ℤ) ^ b := by rw [mul_pow, mul_assoc]
    _ = (-1 : ℤ) ^ a * (-1 : ℤ) ^ b := by rw [← pow_add, Nat.sub_add_cancel hba]

/-- Polynomial Dehn–Sommerville identity:
`H_{K, d}(X) = ∑_{j = 0}^d \tilde{f}_j(K) (X - 1)^{d - j}`. -/
theorem IsEulerianSphere.hPolynomial_eq_sum_X_sub_one_pow [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (h : K.IsEulerianSphere d) :
    K.hPolynomial d =
      ∑ j ∈ Finset.range (d + 1),
        Polynomial.C (K.augFaceCount j : ℤ) * (Polynomial.X - 1) ^ (d - j) := by
  obtain ⟨hK, hd, hchi, hlk⟩ := isEulerianSphere_iff.mp h
  let A : Finset (Finset ι) := insert ∅ hK.toFinset
  have hA : ∀ σ, σ ∈ A ↔ σ = ∅ ∨ σ ∈ K := fun σ ↦ by
    simp [A, Set.Finite.mem_toFinset, mem_faces_iff]
  have hrhs : ∑ j ∈ Finset.range (d + 1),
      Polynomial.C (K.augFaceCount j : ℤ) * (Polynomial.X - 1) ^ (d - j) =
      ∑ τ ∈ A, (Polynomial.X - 1 : Polynomial ℤ) ^ (d - τ.card) := by
    rw [sum_augFaces_eq_sum_range hA hd (fun j ↦ (Polynomial.X - 1 : Polynomial ℤ) ^ (d - j))]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.C_eq_natCast, ← nsmul_eq_mul]
  rw [hrhs, hPolynomial_eq_sum_augFaces hA hd]
  symm
  let term (σ τ : Finset ι) : Polynomial ℤ :=
    Polynomial.X ^ σ.card * (1 - Polynomial.X) ^ (d - σ.card) *
      Polynomial.C ((-1 : ℤ) ^ (d - σ.card) * (-1 : ℤ) ^ (τ.card - σ.card))
  have hexpand : ∀ τ ∈ A, (Polynomial.X - 1 : Polynomial ℤ) ^ (d - τ.card) =
      ∑ σ ∈ A, if σ ⊆ τ then term σ τ else 0 := fun τ hτ ↦ by
    have hτle : τ.card ≤ d := ((hA τ).mp hτ).elim (fun h0 ↦ by simp [h0]) (hd τ)
    have hpowset : τ.powerset = A.filter (· ⊆ τ) := by
      ext σ; simp only [Finset.mem_powerset, Finset.mem_filter, hA]
      refine ⟨fun hsub ↦ ⟨?_, hsub⟩, fun hsub ↦ hsub.2⟩
      rcases σ.eq_empty_or_nonempty with rfl | hσne
      · exact Or.inl rfl
      · exact ((hA τ).mp hτ).elim (fun h0 ↦ absurd (Finset.subset_empty.mp (h0 ▸ hsub))
          hσne.ne_empty) (fun hτK ↦ Or.inr ((K.isRelLowerSet_faces hτK).2 hsub hσne))
    have hsub1 : (Polynomial.X - 1 : Polynomial ℤ) ^ (d - τ.card) =
        Polynomial.C ((-1 : ℤ) ^ (d - τ.card)) * (1 - Polynomial.X) ^ (d - τ.card) := by
      rw [show (Polynomial.X - 1 : Polynomial ℤ) = Polynomial.C (-1) * (1 - Polynomial.X) by
        simp [sub_eq_add_neg, add_comm], mul_pow, ← map_pow]
    calc (Polynomial.X - 1 : Polynomial ℤ) ^ (d - τ.card)
        = (Polynomial.X - 1) ^ (d - τ.card) *
            ∑ σ ∈ τ.powerset, Polynomial.X ^ σ.card * (1 - Polynomial.X) ^ (τ.card - σ.card) := by
          rw [sum_powerset_X_mul_one_sub_X, mul_one]
      _ = ∑ σ ∈ A, if σ ⊆ τ then term σ τ else 0 := by
          rw [hpowset, Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr rfl fun σ hσf ↦ ?_
          have hστ : σ ⊆ τ := (Finset.mem_filter.mp hσf).2
          have hσle : σ.card ≤ τ.card := Finset.card_le_card hστ
          have hsign : (-1 : ℤ) ^ (d - τ.card) =
              (-1 : ℤ) ^ (d - σ.card) * (-1 : ℤ) ^ (τ.card - σ.card) := by
            rw [show d - τ.card = (d - σ.card) - (τ.card - σ.card) by omega,
              neg_one_pow_sub_eq_mul (by omega)]
          have hp : (1 - Polynomial.X : Polynomial ℤ) ^ (d - τ.card) *
              (1 - Polynomial.X) ^ (τ.card - σ.card) = (1 - Polynomial.X) ^ (d - σ.card) := by
            rw [← pow_add, show (d - τ.card) + (τ.card - σ.card) = d - σ.card by omega]
          dsimp only [term]; rw [hsub1, hsign, ← hp]; ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [← Finset.sum_filter]; dsimp only [term]
  rw [← Finset.mul_sum, ← map_sum, ← Finset.mul_sum,
    sum_cofaces_neg_one_pow_eq_one_sub_eulerChar_link hK ((hA σ).mp hσ)]
  have hlink : 1 - (link K σ).eulerChar = (-1 : ℤ) ^ (d - σ.card) := by
    rcases (hA σ).mp hσ with rfl | hσK
    · simpa using hchi
    · exact hlk σ hσK
  rw [hlink, ← mul_pow]; norm_num

/-- Dehn–Sommerville reciprocity equations: `h_{d - k}(K, d) = h_k(K, d)` for `k ≤ d`. -/
theorem IsEulerianSphere.hNumber_sub_eq [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d k : ℕ} (h : K.IsEulerianSphere d) (hk : k ≤ d) :
    K.hNumber d (d - k) = K.hNumber d k := by
  rw [← coeff_sum_augFaceCount_X_sub_one_pow hk, ← h.hPolynomial_eq_sum_X_sub_one_pow, hNumber_def]

end DehnSommerville

/-! ### 2. Simplex boundaries, the two-edge path, and `[Nontrivial]` separation witnesses -/

section Witnesses

variable {ι : Type*}

/-- Euler characteristic of `simplexBoundary V` (`V.card = d + 1`):
`χ(∂Δ(V)) = 1 + (-1)^{d + 1}`. -/
theorem eulerChar_simplexBoundary {V : Finset ι} {d : ℕ} (hV : V.card = d + 1) :
    (simplexBoundary V).eulerChar = 1 + (-1 : ℤ) ^ (d + 1) := by
  classical
  have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
  have hfinS : (simplex V).faces.Finite := finite_faces_simplex V
  have hfinB : (simplexBoundary V).faces.Finite := finite_faces_simplexBoundary V
  have hnotMem : V ∉ hfinB.toFinset := by
    rw [Set.Finite.mem_toFinset, mem_faces_iff]; exact self_notMem_simplexBoundary
  have hto : hfinS.toFinset = insert V hfinB.toFinset := by
    ext σ; simp only [Set.Finite.mem_toFinset, mem_faces_iff, Finset.mem_insert,
      mem_simplex_iff_mem_simplexBoundary_or_eq]
    exact ⟨fun h ↦ h.elim Or.inr (fun h2 ↦ Or.inl h2.2),
      fun h ↦ h.elim (fun h1 ↦ Or.inr ⟨hVne, h1⟩) Or.inl⟩
  have h1 : (simplex V).eulerChar = 1 := eulerChar_simplex hVne
  rw [eulerChar_eq_sum_toFinset hfinS, hto, Finset.sum_insert hnotMem,
    ← eulerChar_eq_sum_toFinset hfinB, hV, pow_succ (-1 : ℤ) (d + 1)] at h1
  linarith

/-- For `V.card = d + 1`, `simplexBoundary V` is an Eulerian sphere complex of rank `d`. -/
theorem isEulerianSphere_simplexBoundary [DecidableEq ι] {V : Finset ι} {d : ℕ}
    (hV : V.card = d + 1) : (simplexBoundary V).IsEulerianSphere d := by
  refine isEulerianSphere_iff.mpr ⟨finite_faces_simplexBoundary V, ?_, ?_, ?_⟩
  · intro σ hσ; have := Finset.card_lt_card (mem_simplexBoundary.mp hσ).2; omega
  · rw [eulerChar_simplexBoundary hV, pow_succ]; ring
  · intro σ hσ
    have hssub : σ ⊂ V := (mem_simplexBoundary.mp hσ).2
    have hlt : σ.card < d + 1 := hV ▸ Finset.card_lt_card hssub
    have hsdiff : (V \ σ).card = (d - σ.card) + 1 := by
      rw [Finset.card_sdiff_of_subset hssub.subset, hV]; omega
    rw [link_simplexBoundary hssub.subset, eulerChar_simplexBoundary hsdiff, pow_succ]; ring

/-- The `h`-polynomial of `simplexBoundary V` (`V.card = d + 1`) equals `∑_{k = 0}^d X^k`. -/
theorem hPolynomial_simplexBoundary {V : Finset ι} {d : ℕ} (hV : V.card = d + 1) :
    (simplexBoundary V).hPolynomial d = ∑ k ∈ Finset.range (d + 1), Polynomial.X ^ k := by
  classical
  let A : Finset (Finset ι) := V.powerset.erase V
  have hA : ∀ σ, σ ∈ A ↔ σ = ∅ ∨ σ ∈ simplexBoundary V := fun σ ↦ by
    simp only [A, Finset.mem_erase, Finset.mem_powerset, mem_simplexBoundary,
      Finset.ssubset_iff_subset_ne, ne_comm]
    refine ⟨fun ⟨hne, hsub⟩ ↦ σ.eq_empty_or_nonempty.imp id (fun hσne ↦ ⟨hσne, hsub, hne⟩), ?_⟩
    rintro (rfl | ⟨_, hsub, hne⟩)
    · exact ⟨fun h ↦ by subst h; simp at hV, Finset.empty_subset V⟩
    · exact ⟨hne, hsub⟩
  have hd : ∀ σ ∈ simplexBoundary V, σ.card ≤ d := fun σ hσ ↦ by
    have := Finset.card_lt_card (mem_simplexBoundary.mp hσ).2; omega
  have hmul_lhs : (simplexBoundary V).hPolynomial d * (1 - Polynomial.X) =
      1 - Polynomial.X ^ (d + 1) := by
    rw [hPolynomial_eq_sum_augFaces hA hd, Finset.sum_mul]
    have hterm : ∀ σ ∈ A,
        (Polynomial.X : Polynomial ℤ) ^ σ.card * (1 - Polynomial.X) ^ (d - σ.card) *
          (1 - Polynomial.X) =
        Polynomial.X ^ σ.card * (1 - Polynomial.X) ^ (V.card - σ.card) := fun σ hσ ↦ by
      have hσle : σ.card ≤ d := ((hA σ).mp hσ).elim (fun h0 ↦ by simp [h0]) (hd σ)
      rw [mul_assoc, ← pow_succ, show d - σ.card + 1 = V.card - σ.card by omega]
    rw [Finset.sum_congr rfl hterm]
    have hadd := Finset.add_sum_erase V.powerset
      (fun σ ↦ (Polynomial.X : Polynomial ℤ) ^ σ.card * (1 - Polynomial.X) ^ (V.card - σ.card))
      (Finset.mem_powerset_self V)
    rw [sum_powerset_X_mul_one_sub_X V, Nat.sub_self, pow_zero, mul_one] at hadd
    exact (eq_sub_of_add_eq' hadd).trans (by rw [hV])
  have hnz : (1 - Polynomial.X : Polynomial ℤ) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p ↦ p.coeff 0) h0; simp at hc
  exact mul_right_cancel₀ hnz
    (hmul_lhs.trans (geom_sum_mul_neg (Polynomial.X : Polynomial ℤ) (d + 1)).symm)

/-- Every `h`-number `h_k(∂Δ(V), d)` (`V.card = d + 1`) equals `1` for `k ≤ d`. -/
theorem hNumber_simplexBoundary {V : Finset ι} {d k : ℕ} (hV : V.card = d + 1) (hk : k ≤ d) :
    (simplexBoundary V).hNumber d k = 1 := by
  rw [hNumber_def, hPolynomial_simplexBoundary hV, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · exact fun _ _ hik ↦ ite_eq_right hik.symm
  · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hmem

/-- The two-edge path `P_3` on `Fin 3` with edges `{0, 1}` and `{1, 2}`. -/
def twoEdgePath : PreAbstractSimplicialComplex (Fin 3) :=
  simplex {0, 1} ⊔ simplex {1, 2}

/-- Definitional equation for `PreAbstractSimplicialComplex.twoEdgePath`. -/
theorem twoEdgePath_def :
    twoEdgePath = simplex ({0, 1} : Finset (Fin 3)) ⊔ simplex {1, 2} := by rfl

/-- Membership characterization for `PreAbstractSimplicialComplex.twoEdgePath`: a finite set `σ` is
a face iff it is nonempty and contained in `{0, 1}` or `{1, 2}`. -/
@[simp, grind =]
theorem mem_twoEdgePath {σ : Finset (Fin 3)} :
    σ ∈ twoEdgePath ↔ σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {1, 2}) := by
  rw [twoEdgePath_def, mem_sup, mem_simplex, mem_simplex, and_or_left]

/-- The two-edge path `twoEdgePath` on `Fin 3` is pure of dimension `1`. -/
theorem isPure_twoEdgePath : twoEdgePath.IsPure 1 := by
  refine isPure_iff.mpr fun σ hσ ↦ ?_
  obtain ⟨_, hsub | hsub⟩ := mem_twoEdgePath.mp hσ
  · exact ⟨{0, 1}, mem_twoEdgePath.mpr ⟨by simp, Or.inl Finset.Subset.rfl⟩, hsub, by decide⟩
  · exact ⟨{1, 2}, mem_twoEdgePath.mpr ⟨by simp, Or.inr Finset.Subset.rfl⟩, hsub, by decide⟩

private theorem faceCount_twoEdgePath_eq (k : ℕ) :
    twoEdgePath.faceCount k =
      ((Finset.univ : Finset (Finset (Fin 3))).filter fun σ ↦
        (σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {1, 2})) ∧ σ.card = k + 1).card := by
  have heq : {σ : Finset (Fin 3) | σ ∈ twoEdgePath ∧ σ.card = k + 1} =
      (((Finset.univ : Finset (Finset (Fin 3))).filter fun σ ↦
        (σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {1, 2})) ∧ σ.card = k + 1) : Set (Finset (Fin 3))) := by
    ext σ; simp
  rw [faceCount_def, heq, Set.ncard_coe_finset]

/-- The two-edge path `twoEdgePath` has `3` vertices (`f_0 = 3`). -/
theorem faceCount_twoEdgePath_zero : twoEdgePath.faceCount 0 = 3 := by
  rw [faceCount_twoEdgePath_eq]; decide

/-- The two-edge path `twoEdgePath` has `2` edges (`f_1 = 2`). -/
theorem faceCount_twoEdgePath_one : twoEdgePath.faceCount 1 = 2 := by
  rw [faceCount_twoEdgePath_eq]; decide

/-- The rank-`2` `h`-polynomial of `twoEdgePath` equals `1 + X`. -/
theorem hPolynomial_twoEdgePath : twoEdgePath.hPolynomial 2 = 1 + Polynomial.X := by
  rw [hPolynomial_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [augFaceCount_zero, augFaceCount_succ, faceCount_twoEdgePath_zero,
    faceCount_twoEdgePath_one, Nat.cast_one, Nat.cast_ofNat, map_one, map_ofNat]; ring

/-- On `twoEdgePath`, `h_0(P_3, 2) = 1`. -/
theorem hNumber_twoEdgePath_zero : twoEdgePath.hNumber 2 0 = 1 := hNumber_zero twoEdgePath 2

/-- On `twoEdgePath`, `h_2(P_3, 2) = 0`. -/
theorem hNumber_twoEdgePath_two : twoEdgePath.hNumber 2 2 = 0 := by
  rw [hNumber_def, hPolynomial_twoEdgePath, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_X]; decide

/-- `twoEdgePath` violates Dehn–Sommerville symmetry at rank `2`: `h_0(P_3, 2) ≠ h_2(P_3, 2)`. -/
theorem hNumber_twoEdgePath_zero_ne_two :
    twoEdgePath.hNumber 2 0 ≠ twoEdgePath.hNumber 2 2 := by
  rw [hNumber_twoEdgePath_zero, hNumber_twoEdgePath_two]; decide

/-- `twoEdgePath` is not an Eulerian sphere complex of rank `2`. -/
theorem not_isEulerianSphere_twoEdgePath : ¬ twoEdgePath.IsEulerianSphere 2 := fun h ↦
  hNumber_twoEdgePath_zero_ne_two (h.hNumber_sub_eq (Nat.zero_le 2)).symm

/-- Non-vacuity positive witness: there exists an Eulerian sphere complex of rank `2` on `Fin 3`. -/
theorem exists_isEulerianSphere_fin_three :
    ∃ K : PreAbstractSimplicialComplex (Fin 3), K.IsEulerianSphere 2 :=
  ⟨simplexBoundary Finset.univ, isEulerianSphere_simplexBoundary (by simp)⟩

/-- Non-tautology negative witness: there exists a complex on `Fin 3` not Eulerian of rank `2`. -/
theorem exists_not_isEulerianSphere_fin_three :
    ∃ K : PreAbstractSimplicialComplex (Fin 3), ¬ K.IsEulerianSphere 2 :=
  ⟨twoEdgePath, not_isEulerianSphere_twoEdgePath⟩

end Witnesses

end PreAbstractSimplicialComplex
