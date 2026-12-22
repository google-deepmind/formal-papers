module

public import PaperLib.AlgebraicTopology.SimplicialComplex.OrientedHomology.Chain
public import Mathlib.LinearAlgebra.Matrix.ToLin

import TauCeti.Algebra.BigOperators.AlternatingSum

/-!
# Oriented Simplicial Boundary Operator

Order-free alternating boundary operator on oriented simplicial chains of an abstract simplicial
complex `K : AbstractSimplicialComplex ι`, sign equivariance under vertex permutations, the
fundamental chain-complex identity `∂_p ∘ ∂_{p+1} = 0`, the `ℤ`-graded extension, compatibility
with subcomplex inclusions, and the incidence-matrix representation relative to orientation
choices. Nothing in this module assumes a linear order on `ι`, and no main definition requires
`[DecidableEq ι]`.

## Main declarations

* `AbstractSimplicialComplex.orientedBoundaryOrdering`,
  `AbstractSimplicialComplex.orientedBoundaryOrdering_permute_swap_adj`,
  `AbstractSimplicialComplex.orientedBoundaryOrdering_permute_swap`,
  `AbstractSimplicialComplex.orientedBoundaryOrdering_permute`,
  `AbstractSimplicialComplex.orientedBoundaryOrdering_of_equiv`: order-free alternating boundary
  on vertex orderings and its sign equivariance under permutations.
* `AbstractSimplicialComplex.orientedBoundarySimplex`,
  `AbstractSimplicialComplex.orientedBoundary`,
  `AbstractSimplicialComplex.orientedBoundaryLinearMap`: the oriented boundary operator on
  oriented simplices and oriented chains, as an additive homomorphism and a `ℤ`-linear map.
* `AbstractSimplicialComplex.OrientedSimplex.faceDelete_faceDelete_of_le`,
  `AbstractSimplicialComplex.orientedBoundary_orientedBoundarySimplex`,
  `AbstractSimplicialComplex.orientedBoundary_comp_orientedBoundary`,
  `AbstractSimplicialComplex.orientedBoundary_orientedBoundary`,
  `AbstractSimplicialComplex.orientedBoundaryLinearMap_comp_orientedBoundaryLinearMap`: the
  order-free double-face-deletion identity and `∂_p ∘ ∂_{p+1} = 0`.
* `AbstractSimplicialComplex.orientedChainIntCast`,
  `AbstractSimplicialComplex.orientedBoundaryInt`,
  `AbstractSimplicialComplex.orientedBoundaryInt_eq_zero_of_nonpos`,
  `AbstractSimplicialComplex.orientedBoundaryInt_ofNat_succ`,
  `AbstractSimplicialComplex.orientedBoundaryInt_comp_orientedBoundaryInt`,
  `AbstractSimplicialComplex.orientedBoundaryInt_orientedBoundaryInt`: `ℤ`-graded oriented
  boundary operator and its vanishing square.
* `AbstractSimplicialComplex.includeSubcomplex_comp_orientedBoundary`,
  `AbstractSimplicialComplex.orientedBoundary_isCarriedBy`,
  `AbstractSimplicialComplex.orientedBoundaryMatrix`,
  `AbstractSimplicialComplex.orientedBoundaryMatrix_entry_mem`,
  `AbstractSimplicialComplex.orientedBoundaryMatrix_eq_toMatrix`,
  `AbstractSimplicialComplex.orientedBoundaryMatrix_mulVec`: subcomplex chain-map compatibility,
  preservation of carrying subcomplexes, and the `{-1, 0, 1}` incidence matrix relative to
  orientation choices.
* `AbstractSimplicialComplex.orientedBoundary_top_fin_three_edge`,
  `AbstractSimplicialComplex.orientedBoundary_top_fin_three_triangle`,
  `AbstractSimplicialComplex.orientedBoundary_orientedBoundary_top_fin_three_triangle`: concrete
  computations on `1`- and `2`-simplices in `⊤ : AbstractSimplicialComplex (Fin 3)`.

## References

* Sanjay Mishra, *Simplicial Homology Groups*, arXiv:2511.03326 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace AbstractSimplicialComplex

universe u

section BoundaryOrdering

variable {ι : Type u}

/-- The order-free alternating boundary of a `(p + 1)`-cell `c` equipped with a vertex ordering
`o`: the alternating sum of the elementary chains of its vertex-deleted codimension-one faces. -/
noncomputable def orientedBoundaryOrdering {K : AbstractSimplicialComplex ι} {p : ℕ}
    (c : K.RealizationCell (p + 1)) (o : SimplexOrdering c.val.val (p + 1)) : K.OrientedChain p :=
  ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • elementaryChain (OrientedSimplex.faceDelete K c o i)

/-- Definitional formula for `orientedBoundaryOrdering`. -/
theorem orientedBoundaryOrdering_def {K : AbstractSimplicialComplex ι} {p : ℕ}
    (c : K.RealizationCell (p + 1)) (o : SimplexOrdering c.val.val (p + 1)) :
    orientedBoundaryOrdering c o =
      ∑ i : Fin (p + 2),
        (-1 : ℤ) ^ (i : ℕ) • elementaryChain (OrientedSimplex.faceDelete K c o i) := rfl

private lemma swap_adj_succAbove_castSucc {p : ℕ} (k : Fin (p + 1)) (j : Fin (p + 1)) :
    Equiv.swap k.castSucc k.succ (k.castSucc.succAbove j) = k.succ.succAbove j := by
  by_cases hlt : j < k
  · have h1 : j.castSucc < k.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
    have h2 : j.castSucc < k.succ := h1.trans Fin.castSucc_lt_succ
    rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2,
      Equiv.swap_apply_of_ne_of_ne h1.ne h2.ne]
  · by_cases heq : j = k
    · subst heq
      rw [Fin.succAbove_of_le_castSucc _ _ le_rfl,
        Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ, Equiv.swap_apply_right]
    · have hgt : k < j := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      have h1 : k.castSucc ≤ j.castSucc := Fin.castSucc_le_castSucc_iff.mpr hgt.le
      have h2 : k.succ ≤ j.castSucc := by
        simpa [Fin.le_def, Fin.val_succ, Fin.val_castSucc] using Nat.succ_le_of_lt hgt
      have hne1 : j.succ ≠ k.castSucc := fun h ↦ by
        have hv := congrArg Fin.val h; simp only [Fin.val_succ, Fin.val_castSucc] at hv; omega
      have hne2 : j.succ ≠ k.succ := Fin.succ_inj.ne.mpr heq
      rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2,
        Equiv.swap_apply_of_ne_of_ne hne1 hne2]

private lemma swap_adj_succAbove_succ {p : ℕ} (k : Fin (p + 1)) (j : Fin (p + 1)) :
    Equiv.swap k.castSucc k.succ (k.succ.succAbove j) = k.castSucc.succAbove j := by
  rw [← swap_adj_succAbove_castSucc k j, Equiv.swap_apply_self]

private lemma faceDelete_permute_swap_adj_castSucc {K : AbstractSimplicialComplex ι} {p : ℕ}
    (c : K.RealizationCell (p + 1)) (o : SimplexOrdering c.val.val (p + 1)) (k : Fin (p + 1)) :
    OrientedSimplex.faceDelete K c (o.permute (Equiv.swap k.castSucc k.succ)) k.castSucc =
      OrientedSimplex.faceDelete K c o k.succ := by
  rw [OrientedSimplex.faceDelete_def, OrientedSimplex.faceDelete_def,
    OrientedSimplex.ofMap_eq_ofMap_iff]
  refine ⟨1, Subgroup.one_mem _, funext fun j ↦ ?_⟩
  simp [OrientedSimplex.faceDeleteEmbedding_apply, swap_adj_succAbove_castSucc]

private lemma faceDelete_permute_swap_adj_succ {K : AbstractSimplicialComplex ι} {p : ℕ}
    (c : K.RealizationCell (p + 1)) (o : SimplexOrdering c.val.val (p + 1)) (k : Fin (p + 1)) :
    OrientedSimplex.faceDelete K c (o.permute (Equiv.swap k.castSucc k.succ)) k.succ =
      OrientedSimplex.faceDelete K c o k.castSucc := by
  rw [OrientedSimplex.faceDelete_def, OrientedSimplex.faceDelete_def,
    OrientedSimplex.ofMap_eq_ofMap_iff]
  refine ⟨1, Subgroup.one_mem _, funext fun j ↦ ?_⟩
  simp [OrientedSimplex.faceDeleteEmbedding_apply, swap_adj_succAbove_succ]

private lemma faceDelete_permute_swap_isOpposite {K : AbstractSimplicialComplex ι} {p : ℕ}
    (c : K.RealizationCell (p + 1)) (o : SimplexOrdering c.val.val (p + 1))
    {u v i : Fin (p + 2)} (huv : u ≠ v) (hiu : i ≠ u) (hiv : i ≠ v) :
    (OrientedSimplex.faceDelete K c o i).IsOpposite
      (OrientedSimplex.faceDelete K c (o.permute (Equiv.swap u v)) i) := by
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hiu.symm
  obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hiv.symm
  have hab : a ≠ b := fun h ↦ huv (ha.symm.trans (h ▸ hb))
  have hcomp : ∀ j : Fin (p + 1),
      Equiv.swap u v (i.succAbove j) = i.succAbove (Equiv.swap a b j) := by
    intro j
    by_cases hja : j = a
    · subst hja
      rw [ha, Equiv.swap_apply_left, Equiv.swap_apply_left, hb]
    · by_cases hjb : j = b
      · subst hjb
        rw [hb, Equiv.swap_apply_right, Equiv.swap_apply_right, ha]
      · have h1 : i.succAbove j ≠ u := fun h ↦ hja (Fin.succAbove_right_injective (h.trans ha.symm))
        have h2 : i.succAbove j ≠ v := fun h ↦ hjb (Fin.succAbove_right_injective (h.trans hb.symm))
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hja hjb]
  have hemb : OrientedSimplex.faceDeleteEmbedding (o.permute (Equiv.swap u v)) i =
      (Equiv.swap a b).toEmbedding.trans (OrientedSimplex.faceDeleteEmbedding o i) := by
    ext j
    simp [OrientedSimplex.faceDeleteEmbedding_apply, hcomp]
  rw [OrientedSimplex.isOpposite_iff]
  refine ⟨RealizationCell.ext ?_, ?_⟩
  · rw [OrientedSimplex.faceDelete_face_val, OrientedSimplex.faceDelete_face_val, hemb]
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨Equiv.swap a b j, by simpa using hj⟩,
      fun ⟨j, hj⟩ ↦ ⟨Equiv.swap a b j, hj⟩⟩
  · intro heq
    have heq' : OrientedSimplex.ofMap K
        ((Equiv.swap a b).toEmbedding.trans (OrientedSimplex.faceDeleteEmbedding o i))
        (by rw [← hemb]; exact OrientedSimplex.mem_faceDelete K c (o.permute (Equiv.swap u v)) i) =
        OrientedSimplex.ofMap K (OrientedSimplex.faceDeleteEmbedding o i)
          (OrientedSimplex.mem_faceDelete K c o i) := by
      have hswap : OrientedSimplex.faceDelete K c (o.permute (Equiv.swap u v)) i =
          OrientedSimplex.ofMap K
            ((Equiv.swap a b).toEmbedding.trans (OrientedSimplex.faceDeleteEmbedding o i))
            (by rw [← hemb]
                exact OrientedSimplex.mem_faceDelete K c (o.permute (Equiv.swap u v)) i) := by
        rw [OrientedSimplex.faceDelete_def, OrientedSimplex.ofMap_eq_ofMap_iff]
        exact ⟨1, Subgroup.one_mem _, funext fun j ↦ by
          simp [OrientedSimplex.faceDeleteEmbedding_apply, hcomp]⟩
      exact hswap.symm.trans heq.symm
    have hnotmem : Equiv.swap a b ∉ alternatingGroup (Fin (p + 1)) := by
      rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap hab]
      decide
    exact OrientedSimplex.ofMap_comp_not_mem_alternatingGroup K
      (OrientedSimplex.faceDeleteEmbedding o i) (OrientedSimplex.mem_faceDelete K c o i)
      (Equiv.swap a b) hnotmem heq'

/-- Swapping two adjacent vertices in an ordering negates its alternating boundary. -/
theorem orientedBoundaryOrdering_permute_swap_adj {K : AbstractSimplicialComplex ι} {p : ℕ}
    (c : K.RealizationCell (p + 1)) (o : SimplexOrdering c.val.val (p + 1)) (k : Fin (p + 1)) :
    orientedBoundaryOrdering c (o.permute (Equiv.swap k.castSucc k.succ)) =
      -orientedBoundaryOrdering c o := by
  let τ : Equiv.Perm (Fin (p + 2)) := Equiv.swap k.castSucc k.succ
  rw [orientedBoundaryOrdering_def, orientedBoundaryOrdering_def, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv τ _ _ fun i ↦ ?_
  by_cases h1 : i = k.castSucc
  · subst h1
    have hτ : τ k.castSucc = k.succ := Equiv.swap_apply_left _ _
    rw [hτ, faceDelete_permute_swap_adj_castSucc, Fin.val_succ, Fin.val_castSucc, pow_succ,
      mul_neg_one, neg_smul, neg_neg]
  · by_cases h2 : i = k.succ
    · subst h2
      have hτ : τ k.succ = k.castSucc := Equiv.swap_apply_right _ _
      rw [hτ, faceDelete_permute_swap_adj_succ, Fin.val_succ, Fin.val_castSucc, pow_succ,
        mul_neg_one, neg_smul]
    · have hτ : τ i = i := Equiv.swap_apply_of_ne_of_ne h1 h2
      rw [hτ]
      have hne : k.castSucc ≠ k.succ := Fin.castSucc_lt_succ.ne
      have hopp := faceDelete_permute_swap_isOpposite c o hne h1 h2
      rw [elementaryChain_eq_neg_of_isOpposite hopp, smul_neg]

private lemma swap_eq_conj_swap {n : ℕ} {a m b : Fin n} (ham : a ≠ m) (hab : a ≠ b)
    (hmb : m ≠ b) :
    Equiv.swap a b = Equiv.swap m b * Equiv.swap a m * Equiv.swap m b := by
  ext x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hxa : x = a
  · subst hxa
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ham hab, Equiv.swap_apply_left,
      Equiv.swap_apply_left]
  · by_cases hxb : x = b
    · subst hxb
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne ham hab]
    · by_cases hxm : x = m
      · subst hxm
        rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) (Ne.symm hmb), Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hxm hxb,
          Equiv.swap_apply_of_ne_of_ne hxa hxm, Equiv.swap_apply_of_ne_of_ne hxm hxb]

private lemma orientedBoundaryOrdering_permute_swap_of_lt {K : AbstractSimplicialComplex ι} {p : ℕ}
    (c : K.RealizationCell (p + 1)) :
    ∀ d : ℕ, ∀ (o : SimplexOrdering c.val.val (p + 1)) (a b : Fin (p + 2)),
      a < b → b.val - a.val = d →
        orientedBoundaryOrdering c (o.permute (Equiv.swap a b)) =
          -orientedBoundaryOrdering c o := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro o a b hab hd
    have hlt : a.val < b.val := hab
    by_cases h1 : b.val = a.val + 1
    · let k : Fin (p + 1) := ⟨a.val, by omega⟩
      have ha : a = k.castSucc := Fin.ext rfl
      have hb : b = k.succ := Fin.ext (by simp [k, h1])
      rw [ha, hb]
      exact orientedBoundaryOrdering_permute_swap_adj c o k
    · let m : Fin (p + 2) := ⟨b.val - 1, by omega⟩
      let k : Fin (p + 1) := ⟨b.val - 1, by omega⟩
      have hm_eq : m = k.castSucc := Fin.ext rfl
      have hb_eq : b = k.succ := Fin.ext (by simp [k]; omega)
      have hm_val : m.val = b.val - 1 := rfl
      have ham : a < m := by change a.val < m.val; omega
      have hmb : m < b := by change m.val < b.val; omega
      have hconj : Equiv.swap a b = Equiv.swap m b * Equiv.swap a m * Equiv.swap m b :=
        swap_eq_conj_swap ham.ne hab.ne hmb.ne
      rw [hconj, ← SimplexOrdering.permute_mul, ← SimplexOrdering.permute_mul, hm_eq, hb_eq,
        orientedBoundaryOrdering_permute_swap_adj, ← hm_eq,
        ih (m.val - a.val) (by rw [hm_val]; omega) _ a m ham rfl, hm_eq,
        orientedBoundaryOrdering_permute_swap_adj, neg_neg]

/-- Swapping any two distinct vertices in an ordering negates its alternating boundary. -/
theorem orientedBoundaryOrdering_permute_swap {K : AbstractSimplicialComplex ι} {p : ℕ}
    (c : K.RealizationCell (p + 1)) (o : SimplexOrdering c.val.val (p + 1))
    {a b : Fin (p + 2)} (hab : a ≠ b) :
    orientedBoundaryOrdering c (o.permute (Equiv.swap a b)) = -orientedBoundaryOrdering c o := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact orientedBoundaryOrdering_permute_swap_of_lt c (b.val - a.val) o a b h rfl
  · rw [Equiv.swap_comm]
    exact orientedBoundaryOrdering_permute_swap_of_lt c (a.val - b.val) o b a h rfl

/-- Permuting a vertex ordering scales its alternating boundary by the sign of the permutation. -/
theorem orientedBoundaryOrdering_permute {K : AbstractSimplicialComplex ι} {p : ℕ}
    (c : K.RealizationCell (p + 1)) (o : SimplexOrdering c.val.val (p + 1))
    (f : Equiv.Perm (Fin (p + 2))) :
    orientedBoundaryOrdering c (o.permute f) =
      (Equiv.Perm.sign f : ℤ) • orientedBoundaryOrdering c o := by
  revert o
  refine Equiv.Perm.swap_induction_on f (fun o ↦ by simp) fun g a b hab ih o ↦ ?_
  rw [← SimplexOrdering.permute_mul, ih (o.permute (Equiv.swap a b)),
    orientedBoundaryOrdering_permute_swap c o hab, smul_neg, map_mul, Equiv.Perm.sign_swap hab,
    Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul, neg_smul]

/-- Orientation-equivalent vertex orderings have the same alternating boundary. -/
theorem orientedBoundaryOrdering_of_equiv {K : AbstractSimplicialComplex ι} {p : ℕ}
    (c : K.RealizationCell (p + 1)) {o₁ o₂ : SimplexOrdering c.val.val (p + 1)} (h : o₁.Equiv o₂) :
    orientedBoundaryOrdering c o₁ = orientedBoundaryOrdering c o₂ := by
  have hsign : Equiv.Perm.sign (SimplexOrdering.permBetween o₁ o₂) = 1 :=
    (SimplexOrdering.equiv_iff_sign_eq_one o₁ o₂).mp h
  rw [← SimplexOrdering.permute_permBetween o₁ o₂, orientedBoundaryOrdering_permute, hsign]
  simp

end BoundaryOrdering

section BoundaryOperator

variable {ι : Type u}

/-- The oriented boundary of an oriented `(p + 1)`-simplex, descended from
`orientedBoundaryOrdering` along orientation equivalence. -/
noncomputable def orientedBoundarySimplex {K : AbstractSimplicialComplex ι} {p : ℕ}
    (σ : K.OrientedSimplex (p + 1)) : K.OrientedChain p :=
  SimplexOrientation.lift (orientedBoundaryOrdering σ.face)
    (fun _ _ h ↦ orientedBoundaryOrdering_of_equiv σ.face h) σ.orient

/-- Definitional equation for `orientedBoundarySimplex`. -/
theorem orientedBoundarySimplex_def {K : AbstractSimplicialComplex ι} {p : ℕ}
    (σ : K.OrientedSimplex (p + 1)) :
    orientedBoundarySimplex σ =
      SimplexOrientation.lift (orientedBoundaryOrdering σ.face)
        (fun _ _ h ↦ orientedBoundaryOrdering_of_equiv σ.face h) σ.orient := rfl

/-- Evaluating `orientedBoundarySimplex` on `OrientedSimplex.ofOrdering` recovers
`orientedBoundaryOrdering`. -/
@[simp, grind =]
theorem orientedBoundarySimplex_ofOrdering (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell (p + 1)) (o : SimplexOrdering c.val.val (p + 1)) :
    orientedBoundarySimplex (OrientedSimplex.ofOrdering K c o) = orientedBoundaryOrdering c o := rfl

/-- Explicit alternating-sum formula for `orientedBoundarySimplex` on an embedding-induced
oriented simplex. -/
theorem orientedBoundarySimplex_ofMap (K : AbstractSimplicialComplex ι) {p : ℕ}
    (g : Fin (p + 2) ↪ ι) (hK : Finset.univ.map g ∈ K)
    (hKi : ∀ i : Fin (p + 2), Finset.univ.map ((Fin.succAboveEmb i).trans g) ∈ K) :
    orientedBoundarySimplex (OrientedSimplex.ofMap K g hK) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        elementaryChain (OrientedSimplex.ofMap K ((Fin.succAboveEmb i).trans g) (hKi i)) := by
  rw [OrientedSimplex.ofMap_def, orientedBoundarySimplex_ofOrdering, orientedBoundaryOrdering_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact congrArg (fun σ ↦ (-1 : ℤ) ^ (i : ℕ) • elementaryChain σ)
    (OrientedSimplex.faceDelete_ofMap K g hK i (hKi i))

/-- Explicit alternating-sum formula for `orientedBoundarySimplex` on an injective vertex tuple. -/
theorem orientedBoundarySimplex_ofTuple [DecidableEq ι] (K : AbstractSimplicialComplex ι) {p : ℕ}
    (g : Fin (p + 2) → ι) (hg : Function.Injective g) (hK : Finset.univ.image g ∈ K)
    (hKi : ∀ i : Fin (p + 2), Finset.univ.image (g ∘ i.succAbove) ∈ K) :
    orientedBoundarySimplex (OrientedSimplex.ofTuple K g hg hK) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        elementaryChain
          (OrientedSimplex.ofTuple K (g ∘ i.succAbove)
            (hg.comp Fin.succAbove_right_injective) (hKi i)) := by
  rw [OrientedSimplex.ofTuple_def,
    orientedBoundarySimplex_ofMap K ⟨g, hg⟩ (by rwa [Finset.map_eq_image])
      (fun i ↦ by
        have hmap : Finset.univ.map ((Fin.succAboveEmb i).trans ⟨g, hg⟩) =
            Finset.univ.image (g ∘ i.succAbove) := by
          ext x
          simp
        rw [hmap]
        exact hKi i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2

/-- Reversing the orientation of a `(p + 1)`-simplex negates its oriented boundary. -/
theorem orientedBoundarySimplex_opposite {K : AbstractSimplicialComplex ι} {p : ℕ}
    {hp : 1 ≤ p + 1} (σ : K.OrientedSimplex (p + 1)) :
    orientedBoundarySimplex (σ.opposite hp) = -orientedBoundarySimplex σ := by
  obtain ⟨o, ho⟩ := σ.exists_ofOrdering
  rw [← ho, OrientedSimplex.opposite_ofOrdering, orientedBoundarySimplex_ofOrdering,
    orientedBoundarySimplex_ofOrdering]
  have h01 : (⟨0, by omega⟩ : Fin (p + 2)) ≠ ⟨1, by omega⟩ := by simp
  exact orientedBoundaryOrdering_permute_swap σ.face o h01

/-- Oppositely oriented `(p + 1)`-simplices have negated oriented boundaries. -/
theorem orientedBoundarySimplex_of_isOpposite {K : AbstractSimplicialComplex ι} {p : ℕ}
    {σ σ' : K.OrientedSimplex (p + 1)} (h : σ.IsOpposite σ') :
    orientedBoundarySimplex σ' = -orientedBoundarySimplex σ := by
  have hp : 1 ≤ p + 1 := Nat.succ_le_succ (Nat.zero_le p)
  rw [(OrientedSimplex.isOpposite_iff_eq_opposite hp σ σ').mp h]
  exact orientedBoundarySimplex_opposite (hp := hp) σ

/-- The oriented simplicial boundary homomorphism `∂_p : C_{p+1}(K) →+ C_p(K)`, obtained via
the universal property of `K.OrientedChain (p + 1)`. -/
noncomputable def orientedBoundary (K : AbstractSimplicialComplex ι) (p : ℕ) :
    K.OrientedChain (p + 1) →+ K.OrientedChain p :=
  OrientedChain.lift (orientedBoundarySimplex (K := K) (p := p))
    orientedBoundarySimplex_of_isOpposite

/-- Definitional equation for `orientedBoundary`. -/
theorem orientedBoundary_def (K : AbstractSimplicialComplex ι) (p : ℕ) :
    orientedBoundary K p =
      OrientedChain.lift (orientedBoundarySimplex (K := K) (p := p))
        orientedBoundarySimplex_of_isOpposite := rfl

/-- Evaluating `orientedBoundary` on an elementary chain recovers `orientedBoundarySimplex`. -/
@[simp, grind =]
theorem orientedBoundary_elementaryChain {K : AbstractSimplicialComplex ι} {p : ℕ}
    (σ : K.OrientedSimplex (p + 1)) :
    orientedBoundary K p (elementaryChain σ) = orientedBoundarySimplex σ :=
  OrientedChain.lift_elementaryChain _ _ σ

/-- Explicit alternating-sum formula for the boundary of an `ofOrdering` elementary chain. -/
theorem orientedBoundary_elementaryChain_ofOrdering (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell (p + 1)) (o : SimplexOrdering c.val.val (p + 1)) :
    orientedBoundary K p (elementaryChain (OrientedSimplex.ofOrdering K c o)) =
      ∑ i : Fin (p + 2),
        (-1 : ℤ) ^ (i : ℕ) • elementaryChain (OrientedSimplex.faceDelete K c o i) := by
  rw [orientedBoundary_elementaryChain, orientedBoundarySimplex_ofOrdering,
    orientedBoundaryOrdering_def]

/-- Explicit alternating-sum formula for the boundary of an `ofTuple` elementary chain. -/
theorem orientedBoundary_elementaryChain_ofTuple [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) {p : ℕ}
    (g : Fin (p + 2) → ι) (hg : Function.Injective g) (hK : Finset.univ.image g ∈ K)
    (hKi : ∀ i : Fin (p + 2), Finset.univ.image (g ∘ i.succAbove) ∈ K) :
    orientedBoundary K p (elementaryChain (OrientedSimplex.ofTuple K g hg hK)) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        elementaryChain
          (OrientedSimplex.ofTuple K (g ∘ i.succAbove)
            (hg.comp Fin.succAbove_right_injective) (hKi i)) := by
  rw [orientedBoundary_elementaryChain, orientedBoundarySimplex_ofTuple K g hg hK hKi]

/-- Reversing the orientation of a `(p + 1)`-simplex negates the boundary of its elementary
chain. -/
theorem orientedBoundary_elementaryChain_opposite {K : AbstractSimplicialComplex ι} {p : ℕ}
    {hp : 1 ≤ p + 1} (σ : K.OrientedSimplex (p + 1)) :
    orientedBoundary K p (elementaryChain (σ.opposite hp)) =
      -orientedBoundary K p (elementaryChain σ) := by
  rw [orientedBoundary_elementaryChain, orientedBoundary_elementaryChain,
    orientedBoundarySimplex_opposite (hp := hp)]

/-- Boundary formula for an oriented `1`-simplex `[g 0, g 1] ↦ [g 1] - [g 0]`. -/
theorem orientedBoundary_elementaryChain_zero_succ [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (g : Fin 2 → ι) (hg : Function.Injective g)
    (hK : Finset.univ.image g ∈ K)
    (h0 : Finset.univ.image (fun _ : Fin 1 ↦ g 1) ∈ K)
    (h1 : Finset.univ.image (fun _ : Fin 1 ↦ g 0) ∈ K) :
    orientedBoundary K 0 (elementaryChain (OrientedSimplex.ofTuple K g hg hK)) =
      elementaryChain
        (OrientedSimplex.ofTuple K (fun _ : Fin 1 ↦ g 1)
          (fun _ _ _ ↦ Fin.ext (by omega)) h0) -
      elementaryChain
        (OrientedSimplex.ofTuple K (fun _ : Fin 1 ↦ g 0)
          (fun _ _ _ ↦ Fin.ext (by omega)) h1) := by
  have hKi : ∀ i : Fin 2, Finset.univ.image (g ∘ i.succAbove) ∈ K := by
    intro i
    fin_cases i
    · simpa [Function.comp_def] using h0
    · simpa [Function.comp_def] using h1
  rw [orientedBoundary_elementaryChain_ofTuple K g hg hK hKi, Fin.sum_univ_two]
  have hcomp0 : g ∘ (0 : Fin 2).succAbove = fun _ : Fin 1 ↦ g 1 := by
    ext j; fin_cases j; rfl
  have hcomp1 : g ∘ (1 : Fin 2).succAbove = fun _ : Fin 1 ↦ g 0 := by
    ext j; fin_cases j; rfl
  have hs0 : OrientedSimplex.ofTuple K (g ∘ (0 : Fin 2).succAbove)
      (hg.comp Fin.succAbove_right_injective) (hKi 0) =
      OrientedSimplex.ofTuple K (fun _ : Fin 1 ↦ g 1)
        (fun _ _ _ ↦ Fin.ext (by omega)) h0 :=
    (OrientedSimplex.ofTuple_eq_ofTuple_iff K _ _ _ _).mpr
      ⟨1, Subgroup.one_mem _, by simpa using hcomp0⟩
  have hs1 : OrientedSimplex.ofTuple K (g ∘ (1 : Fin 2).succAbove)
      (hg.comp Fin.succAbove_right_injective) (hKi 1) =
      OrientedSimplex.ofTuple K (fun _ : Fin 1 ↦ g 0)
        (fun _ _ _ ↦ Fin.ext (by omega)) h1 :=
    (OrientedSimplex.ofTuple_eq_ofTuple_iff K _ _ _ _).mpr
      ⟨1, Subgroup.one_mem _, by simpa using hcomp1⟩
  rw [hs0, hs1]
  simp [sub_eq_add_neg]

/-- The `ℤ`-linear map version of `orientedBoundary`. -/
noncomputable def orientedBoundaryLinearMap (K : AbstractSimplicialComplex ι) (p : ℕ) :
    K.OrientedChain (p + 1) →ₗ[ℤ] K.OrientedChain p :=
  (orientedBoundary K p).toIntLinearMap

/-- Definitional equation for `orientedBoundaryLinearMap`. -/
theorem orientedBoundaryLinearMap_def (K : AbstractSimplicialComplex ι) (p : ℕ) :
    orientedBoundaryLinearMap K p = (orientedBoundary K p).toIntLinearMap := rfl

/-- Applying `orientedBoundaryLinearMap K p` coincides with `orientedBoundary K p`. -/
@[simp]
theorem orientedBoundaryLinearMap_apply (K : AbstractSimplicialComplex ι) (p : ℕ)
    (c : K.OrientedChain (p + 1)) :
    orientedBoundaryLinearMap K p c = orientedBoundary K p c := rfl

end BoundaryOperator

section BoundarySquaredZero

variable {ι : Type u}

private lemma succAbove_castSucc_succAbove_eq {p : ℕ} {i j : Fin (p + 2)} (hij : i ≤ j)
    (k : Fin (p + 1)) :
    i.castSucc.succAbove (j.succAbove k) = j.succ.succAbove (i.succAbove k) := by
  by_cases hki : k.castSucc < i
  · have hkj : k.castSucc < j := lt_of_lt_of_le hki hij
    rw [Fin.succAbove_of_castSucc_lt _ _ hkj, Fin.succAbove_of_castSucc_lt _ _ hki,
      Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hki),
      Fin.succAbove_of_castSucc_lt _ _
        ((Fin.castSucc_lt_castSucc_iff.mpr hkj).trans Fin.castSucc_lt_succ)]
  · have hik : i ≤ k.castSucc := not_lt.mp hki
    by_cases hkj : k.castSucc < j
    · have hle1 : i.castSucc ≤ k.castSucc.castSucc := Fin.castSucc_le_castSucc_iff.mpr hik
      have hlt2 : k.succ.castSucc < j.succ := by
        have hkjv : k.val < j.val := hkj; change k.val + 1 < j.val + 1; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ hkj, Fin.succAbove_of_le_castSucc _ _ hle1,
        Fin.succAbove_of_le_castSucc _ _ hik, Fin.succAbove_of_castSucc_lt _ _ hlt2]
      ext; simp
    · have hjk : j ≤ k.castSucc := not_lt.mp hkj
      have hle1 : i.castSucc ≤ k.succ.castSucc := by
        have hikv : i.val ≤ k.val := hik; change i.val ≤ k.val + 1; omega
      have hle2 : j.succ ≤ k.succ.castSucc := by
        have hjkv : j.val ≤ k.val := hjk; change j.val + 1 ≤ k.val + 1; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hjk, Fin.succAbove_of_le_castSucc _ _ hle1,
        Fin.succAbove_of_le_castSucc _ _ hik, Fin.succAbove_of_le_castSucc _ _ hle2]

/-- Order-free double-face-deletion identity: deleting vertex `i` then `j` (`i ≤ j`) yields the
same oriented `p`-simplex as deleting vertex `j + 1` then `i`. -/
theorem OrientedSimplex.faceDelete_faceDelete_of_le (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell (p + 2)) (o : SimplexOrdering c.val.val (p + 2))
    {i j : Fin (p + 2)} (hij : i ≤ j) :
    OrientedSimplex.faceDelete K (OrientedSimplex.faceDelete K c o i.castSucc).face
        (SimplexOrdering.ofEmbedding (OrientedSimplex.faceDeleteEmbedding o i.castSucc)) j =
      OrientedSimplex.faceDelete K (OrientedSimplex.faceDelete K c o j.succ).face
        (SimplexOrdering.ofEmbedding (OrientedSimplex.faceDeleteEmbedding o j.succ)) i := by
  rw [OrientedSimplex.faceDelete_def
        (c := (OrientedSimplex.faceDelete K c o i.castSucc).face)
        (o := SimplexOrdering.ofEmbedding (OrientedSimplex.faceDeleteEmbedding o i.castSucc)),
      OrientedSimplex.faceDelete_def
        (c := (OrientedSimplex.faceDelete K c o j.succ).face)
        (o := SimplexOrdering.ofEmbedding (OrientedSimplex.faceDeleteEmbedding o j.succ)),
      OrientedSimplex.ofMap_eq_ofMap_iff]
  refine ⟨1, Subgroup.one_mem _, funext fun k ↦ ?_⟩
  simp [OrientedSimplex.faceDeleteEmbedding_apply, succAbove_castSucc_succAbove_eq hij k]

/-- Applying `∂_p` to the oriented boundary of any `(p + 2)`-simplex gives `0`. -/
theorem orientedBoundary_orientedBoundarySimplex {K : AbstractSimplicialComplex ι} {p : ℕ}
    (σ : K.OrientedSimplex (p + 2)) :
    orientedBoundary K p (orientedBoundarySimplex σ) = 0 := by
  obtain ⟨o, ho⟩ := σ.exists_ofOrdering
  rw [← ho, orientedBoundarySimplex_ofOrdering, orientedBoundaryOrdering_def, map_sum]
  have hterm : ∀ i : Fin (p + 3),
      orientedBoundary K p
        ((-1 : ℤ) ^ (i : ℕ) • elementaryChain (OrientedSimplex.faceDelete K σ.face o i)) =
        (-1 : ℤ) ^ (i : ℕ) •
          ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) •
            elementaryChain
              (OrientedSimplex.faceDelete K (OrientedSimplex.faceDelete K σ.face o i).face
                (SimplexOrdering.ofEmbedding (OrientedSimplex.faceDeleteEmbedding o i)) j) := by
    intro i
    rw [map_zsmul, orientedBoundary_elementaryChain]
    rfl
  simp_rw [hterm]
  exact TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
    (fun i j ↦
      elementaryChain
        (OrientedSimplex.faceDelete K (OrientedSimplex.faceDelete K σ.face o i).face
          (SimplexOrdering.ofEmbedding (OrientedSimplex.faceDeleteEmbedding o i)) j))
    fun i j hij ↦ congrArg elementaryChain
      (OrientedSimplex.faceDelete_faceDelete_of_le K σ.face o hij).symm

/-- The fundamental chain-complex identity: `∂_p ∘ ∂_{p+1} = 0`. -/
theorem orientedBoundary_comp_orientedBoundary (K : AbstractSimplicialComplex ι) (p : ℕ) :
    (orientedBoundary K p).comp (orientedBoundary K (p + 1)) = 0 :=
  OrientedChain.hom_ext_elementaryChain fun σ ↦ by
    simp [orientedBoundary_orientedBoundarySimplex]

/-- Applying `∂_p` after `∂_{p+1}` annihilates every oriented `(p + 2)`-chain. -/
@[simp]
theorem orientedBoundary_orientedBoundary (K : AbstractSimplicialComplex ι) (p : ℕ)
    (c : K.OrientedChain (p + 2)) :
    orientedBoundary K p (orientedBoundary K (p + 1) c) = 0 :=
  DFunLike.congr_fun (orientedBoundary_comp_orientedBoundary K p) c

/-- The `ℤ`-linear composition `orientedBoundaryLinearMap K p ∘ₗ orientedBoundaryLinearMap K (p+1)`
is zero. -/
theorem orientedBoundaryLinearMap_comp_orientedBoundaryLinearMap (K : AbstractSimplicialComplex ι)
    (p : ℕ) :
    orientedBoundaryLinearMap K p ∘ₗ orientedBoundaryLinearMap K (p + 1) = 0 :=
  LinearMap.ext fun c ↦ orientedBoundary_orientedBoundary K p c

end BoundarySquaredZero

section GradedBoundary

variable {ι : Type u}

/-- Canonical additive isomorphism transporting `K.OrientedChainInt p` along a degree equality
`p = q`. -/
def orientedChainIntCast (K : AbstractSimplicialComplex ι) {p q : ℤ} (h : p = q) :
    K.OrientedChainInt p ≃+ K.OrientedChainInt q :=
  h ▸ AddEquiv.refl _

/-- Transporting along reflexivity is the identity. -/
@[simp]
theorem orientedChainIntCast_rfl (K : AbstractSimplicialComplex ι) (p : ℤ)
    (c : K.OrientedChainInt p) :
    orientedChainIntCast K rfl c = c := rfl

/-- Composing two degree transports along `p = q` and `q = r` yields the transport along `p = r`. -/
@[simp]
theorem orientedChainIntCast_trans (K : AbstractSimplicialComplex ι) {p q r : ℤ}
    (hpq : p = q) (hqr : q = r) (c : K.OrientedChainInt p) :
    orientedChainIntCast K hqr (orientedChainIntCast K hpq c) =
      orientedChainIntCast K (hpq.trans hqr) c := by
  subst hpq; subst hqr; rfl

/-- The `ℤ`-graded oriented boundary operator `∂_p : C_p(K) →+ C_{p-1}(K)`, agreeing with
`orientedBoundary K q` in positive degree `p = q + 1` and vanishing for `p ≤ 0`. -/
noncomputable def orientedBoundaryInt (K : AbstractSimplicialComplex ι) :
    (p : ℤ) → K.OrientedChainInt p →+ K.OrientedChainInt (p - 1)
  | Int.ofNat 0 => 0
  | Int.ofNat (q + 1) =>
    (orientedChainIntCast K
      (by change (q : ℤ) = ((q + 1 : ℕ) : ℤ) - 1; omega :
        (q : ℤ) = (Int.ofNat (q + 1) : ℤ) - 1)).toAddMonoidHom.comp
      ((orientedChainIntEquivNat K q).symm.toAddMonoidHom.comp
        ((orientedBoundary K q).comp (orientedChainIntEquivNat K (q + 1)).toAddMonoidHom))
  | Int.negSucc _ => 0

/-- The `ℤ`-graded boundary operator vanishes in all non-positive degrees. -/
theorem orientedBoundaryInt_eq_zero_of_nonpos (K : AbstractSimplicialComplex ι) {p : ℤ}
    (hp : p ≤ 0) : orientedBoundaryInt K p = 0 := by
  cases p with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ q =>
      have hpos : (0 : ℤ) < ((q + 1 : ℕ) : ℤ) := by omega
      change (0 : ℤ) < Int.ofNat (q + 1) at hpos
      omega
  | negSucc _ => rfl

/-- Evaluating `orientedBoundaryInt` in positive degree `(q + 1 : ℕ)` recovers
`orientedBoundary K q` via `orientedChainIntEquivNat` and `orientedChainIntCast`. -/
theorem orientedBoundaryInt_ofNat_succ (K : AbstractSimplicialComplex ι) (q : ℕ)
    (c : K.OrientedChain (q + 1)) :
    orientedBoundaryInt K ((q + 1 : ℕ) : ℤ) ((orientedChainIntEquivNat K (q + 1)).symm c) =
      orientedChainIntCast K (by omega : (q : ℤ) = ((q + 1 : ℕ) : ℤ) - 1)
        ((orientedChainIntEquivNat K q).symm (orientedBoundary K q c)) := by
  change orientedChainIntCast K _
      ((orientedChainIntEquivNat K q).symm
        (orientedBoundary K q
          (orientedChainIntEquivNat K (q + 1) ((orientedChainIntEquivNat K (q + 1)).symm c)))) = _
  rw [(orientedChainIntEquivNat K (q + 1)).apply_symm_apply]

/-- Transporting the output of `orientedBoundaryInt` at degree `p = q + 1` back to degree `q`
matches `orientedBoundary K q`. -/
theorem orientedChainIntEquivNat_orientedBoundaryInt (K : AbstractSimplicialComplex ι)
    {p : ℤ} {q : ℕ} (hp : p = (q + 1 : ℕ)) (hp' : p - 1 = q) (c : K.OrientedChainInt p) :
    orientedChainIntEquivNat K q (orientedChainIntCast K hp' (orientedBoundaryInt K p c)) =
      orientedBoundary K q (orientedChainIntEquivNat K (q + 1) (orientedChainIntCast K hp c)) := by
  subst hp
  have h := orientedBoundaryInt_ofNat_succ K q (orientedChainIntEquivNat K (q + 1) c)
  rw [(orientedChainIntEquivNat K (q + 1)).symm_apply_apply] at h
  rw [h, orientedChainIntCast_trans, orientedChainIntCast_rfl,
    (orientedChainIntEquivNat K q).apply_symm_apply, orientedChainIntCast_rfl]

/-- The `ℤ`-graded boundary operator satisfies `∂_{p-1} ∘ ∂_p = 0` for every integer degree `p`. -/
theorem orientedBoundaryInt_comp_orientedBoundaryInt (K : AbstractSimplicialComplex ι) (p : ℤ) :
    (orientedBoundaryInt K (p - 1)).comp (orientedBoundaryInt K p) = 0 := by
  by_cases hp0 : p ≤ 0
  · rw [orientedBoundaryInt_eq_zero_of_nonpos K hp0, AddMonoidHom.comp_zero]
  · by_cases hp1 : p - 1 ≤ 0
    · rw [orientedBoundaryInt_eq_zero_of_nonpos K hp1, AddMonoidHom.zero_comp]
    · obtain ⟨q, hq⟩ : ∃ q : ℕ, p = ((q + 2 : ℕ) : ℤ) :=
        ⟨(p - 2).toNat, by omega⟩
      ext c
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply]
      have h1 : p - 1 = ((q + 1 : ℕ) : ℤ) := by omega
      have h2 : p - 1 - 1 = (q : ℤ) := by omega
      apply (orientedChainIntCast K h2).injective
      apply (orientedChainIntEquivNat K q).injective
      rw [map_zero, map_zero, orientedChainIntEquivNat_orientedBoundaryInt K h1 h2,
        orientedChainIntEquivNat_orientedBoundaryInt K hq h1,
        orientedBoundary_orientedBoundary]

/-- Applying `∂_{p-1}` after `∂_p` annihilates every `ℤ`-graded oriented chain. -/
@[simp]
theorem orientedBoundaryInt_orientedBoundaryInt (K : AbstractSimplicialComplex ι) (p : ℤ)
    (c : K.OrientedChainInt p) :
    orientedBoundaryInt K (p - 1) (orientedBoundaryInt K p c) = 0 :=
  DFunLike.congr_fun (orientedBoundaryInt_comp_orientedBoundaryInt K p) c

end GradedBoundary

section SubcomplexAndMatrix

variable {ι : Type u}

/-- Subcomplex inclusion commutes with the oriented boundary operator. -/
theorem includeSubcomplex_comp_orientedBoundary {L K : AbstractSimplicialComplex ι}
    (hLK : L ≤ K) (p : ℕ) :
    (includeSubcomplex hLK p).comp (orientedBoundary L p) =
      (orientedBoundary K p).comp (includeSubcomplex hLK (p + 1)) := by
  refine OrientedChain.hom_ext_elementaryChain fun σ ↦ ?_
  obtain ⟨o, ho⟩ := σ.exists_ofOrdering
  rw [← ho]
  let cK : K.RealizationCell (p + 1) := ⟨⟨σ.face.val.val, hLK σ.face.val.property⟩, σ.face.property⟩
  have hinc :
      includeSubcomplex hLK (p + 1) (elementaryChain (OrientedSimplex.ofOrdering L σ.face o)) =
        elementaryChain (OrientedSimplex.ofOrdering K cK o) := by
    rw [includeSubcomplex_elementaryChain]
    rfl
  simp only [AddMonoidHom.comp_apply, hinc, orientedBoundary_elementaryChain_ofOrdering, map_sum,
    map_zsmul, includeSubcomplex_elementaryChain]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rfl

/-- The oriented boundary of a chain carried by a subcomplex `L` is again carried by `L`. -/
theorem orientedBoundary_isCarriedBy {K L : AbstractSimplicialComplex ι} {p : ℕ}
    {c : K.OrientedChain (p + 1)} (hc : c.IsCarriedBy L) :
    (orientedBoundary K p c).IsCarriedBy L := by
  obtain ⟨ω⟩ := nonempty_orientationChoice K (p + 1)
  rw [eq_finsupp_sum_elementaryChain ω c, Finsupp.sum, map_sum]
  refine Finset.sum_induction _ (OrientedChain.IsCarriedBy L)
    (fun _ _ ↦ OrientedChain.isCarriedBy_add) (OrientedChain.isCarriedBy_zero L) fun x hx ↦ ?_
  rw [map_zsmul]
  refine OrientedChain.isCarriedBy_zsmul _ ?_
  have hxL : x.val.val ∈ L := by
    by_contra hnot
    have hzero : c (ω.simplex x) = 0 := hc (ω.simplex x) hnot
    simp only [Finsupp.mem_support_iff, orientedChainEquivFinsupp_apply] at hx
    exact hx hzero
  obtain ⟨o, ho⟩ := (ω.simplex x).exists_ofOrdering
  rw [← ho, orientedBoundary_elementaryChain_ofOrdering]
  refine Finset.sum_induction _ (OrientedChain.IsCarriedBy L)
    (fun _ _ ↦ OrientedChain.isCarriedBy_add) (OrientedChain.isCarriedBy_zero L) fun i _ ↦ ?_
  refine OrientedChain.isCarriedBy_zsmul _ ?_
  rw [OrientedChain.isCarriedBy_elementaryChain_iff]
  refine L.isRelLowerSet_faces.mem_of_le hxL ?_ ?_
  · intro v hv
    exact ((OrientedSimplex.mem_faceDelete_face_iff K x o i v).mp hv).1
  · rw [OrientedSimplex.faceDelete_face_val]
    exact Finset.univ_nonempty.map

private lemma faceDelete_face_injective (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell (p + 1)) (o : SimplexOrdering c.val.val (p + 1)) :
    Function.Injective (fun i : Fin (p + 2) ↦ (OrientedSimplex.faceDelete K c o i).face) := by
  intro i j hij
  dsimp only at hij
  have hmem : (o i : ι) ∉ (OrientedSimplex.faceDelete K c o i).face.val.val := by
    rw [OrientedSimplex.mem_faceDelete_face_iff]
    exact fun h ↦ h.2 rfl
  rw [hij, OrientedSimplex.mem_faceDelete_face_iff] at hmem
  by_contra hne
  exact hmem ⟨(o i).property, fun h ↦ hne (o.injective (Subtype.ext h))⟩

/-- The incidence matrix of `orientedBoundary K p` relative to orientation choices `ω₁` in degree
`p + 1` and `ω₀` in degree `p`. -/
noncomputable def orientedBoundaryMatrix {K : AbstractSimplicialComplex ι} {p : ℕ}
    (ω₁ : K.OrientationChoice (p + 1)) (ω₀ : K.OrientationChoice p) :
    Matrix (K.RealizationCell p) (K.RealizationCell (p + 1)) ℤ :=
  fun d c ↦ (orientedBoundary K p (elementaryChain (ω₁.simplex c))) (ω₀.simplex d)

/-- Definitional equation for `orientedBoundaryMatrix`. -/
theorem orientedBoundaryMatrix_def {K : AbstractSimplicialComplex ι} {p : ℕ}
    (ω₁ : K.OrientationChoice (p + 1)) (ω₀ : K.OrientationChoice p) :
    orientedBoundaryMatrix ω₁ ω₀ =
      fun d c ↦ (orientedBoundary K p (elementaryChain (ω₁.simplex c))) (ω₀.simplex d) := rfl

/-- Evaluating `orientedBoundaryMatrix ω₁ ω₀` at `(d, c)` returns the coefficient of `ω₀.simplex d`
in `∂(ω₁.simplex c)`. -/
@[simp, grind =]
theorem orientedBoundaryMatrix_apply {K : AbstractSimplicialComplex ι} {p : ℕ}
    (ω₁ : K.OrientationChoice (p + 1)) (ω₀ : K.OrientationChoice p)
    (d : K.RealizationCell p) (c : K.RealizationCell (p + 1)) :
    orientedBoundaryMatrix ω₁ ω₀ d c =
      (orientedBoundary K p (elementaryChain (ω₁.simplex c))) (ω₀.simplex d) := rfl

/-- Every entry of the oriented boundary incidence matrix belongs to `{1, -1, 0}`. -/
theorem orientedBoundaryMatrix_entry_mem {K : AbstractSimplicialComplex ι} {p : ℕ}
    (ω₁ : K.OrientationChoice (p + 1)) (ω₀ : K.OrientationChoice p)
    (d : K.RealizationCell p) (c : K.RealizationCell (p + 1)) :
    orientedBoundaryMatrix ω₁ ω₀ d c = 1 ∨
      orientedBoundaryMatrix ω₁ ω₀ d c = -1 ∨
        orientedBoundaryMatrix ω₁ ω₀ d c = 0 := by
  obtain ⟨o, ho⟩ := SimplexOrientation.mk_surjective (ω₁ c)
  have hsimplex : ω₁.simplex c = OrientedSimplex.ofOrdering K c o := by
    rw [OrientationChoice.simplex_def, OrientedSimplex.ofOrdering_def, ho]
  rw [orientedBoundaryMatrix_apply, hsimplex, orientedBoundary_elementaryChain_ofOrdering,
    OrientedChain.sum_apply]
  by_cases hex : ∃ i : Fin (p + 2), (OrientedSimplex.faceDelete K c o i).face = d
  · obtain ⟨i₀, hi₀⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · simp only [OrientedChain.zsmul_apply, smul_eq_mul]
      rcases eq_or_isOpposite_orientationChoice_simplex ω₀
          (OrientedSimplex.faceDelete K c o i₀) with heq | hopp
      · rw [hi₀] at heq
        rw [heq, elementaryChain_apply_self, mul_one]
        rcases Nat.even_or_odd (i₀ : ℕ) with hev | hodd
        · exact Or.inl hev.neg_one_pow
        · exact Or.inr (Or.inl hodd.neg_one_pow)
      · rw [hi₀] at hopp
        rw [elementaryChain_apply_of_isOpposite hopp, mul_neg_one]
        rcases Nat.even_or_odd (i₀ : ℕ) with hev | hodd
        · exact Or.inr (Or.inl (by rw [hev.neg_one_pow]))
        · exact Or.inl (by rw [hodd.neg_one_pow, neg_neg])
    · intro i _ hne
      have hface : (ω₀.simplex d).face ≠ (OrientedSimplex.faceDelete K c o i).face := by
        rw [OrientationChoice.simplex_face, ← hi₀]
        exact fun h ↦ hne (faceDelete_face_injective K c o h.symm)
      rw [OrientedChain.zsmul_apply, elementaryChain_apply_of_ne_face hface, smul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
  · right; right
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hface : (ω₀.simplex d).face ≠ (OrientedSimplex.faceDelete K c o i).face := by
      rw [OrientationChoice.simplex_face]
      exact fun h ↦ hex ⟨i, h.symm⟩
    rw [OrientedChain.zsmul_apply, elementaryChain_apply_of_ne_face hface, smul_zero]

/-- On finite cell sets, `orientedBoundaryMatrix ω₁ ω₀` coincides with `LinearMap.toMatrix` of
`orientedBoundaryLinearMap K p` in the bases `orientedChainBasis ω₁` and
`orientedChainBasis ω₀`. -/
theorem orientedBoundaryMatrix_eq_toMatrix {K : AbstractSimplicialComplex ι} {p : ℕ}
    (ω₁ : K.OrientationChoice (p + 1)) (ω₀ : K.OrientationChoice p)
    [Finite (K.RealizationCell p)] [Fintype (K.RealizationCell (p + 1))]
    [DecidableEq (K.RealizationCell (p + 1))] :
    LinearMap.toMatrix (orientedChainBasis ω₁) (orientedChainBasis ω₀)
        (orientedBoundaryLinearMap K p) =
      orientedBoundaryMatrix ω₁ ω₀ := by
  ext d c
  rw [LinearMap.toMatrix_apply, orientedChainBasis_apply, orientedChainBasis_repr_apply,
    orientedBoundaryLinearMap_apply, orientedBoundaryMatrix_apply]

/-- Multiplying the coordinate vector of a `(p + 1)`-chain by `orientedBoundaryMatrix ω₁ ω₀`
computes the coordinate vector of its oriented boundary. -/
theorem orientedBoundaryMatrix_mulVec {K : AbstractSimplicialComplex ι} {p : ℕ}
    (ω₁ : K.OrientationChoice (p + 1)) (ω₀ : K.OrientationChoice p)
    [Fintype (K.RealizationCell (p + 1))]
    (x : K.OrientedChain (p + 1)) :
    (orientedBoundaryMatrix ω₁ ω₀).mulVec (fun c ↦ orientedChainEquivFinsupp ω₁ x c) =
      fun d ↦ orientedChainEquivFinsupp ω₀ (orientedBoundary K p x) d := by
  ext d
  rw [Matrix.mulVec, dotProduct, orientedChainEquivFinsupp_apply]
  have hsum : x = ∑ c : K.RealizationCell (p + 1),
      orientedChainEquivFinsupp ω₁ x c • elementaryChain (ω₁.simplex c) := by
    conv_lhs => rw [eq_finsupp_sum_elementaryChain ω₁ x]
    exact Finsupp.sum_fintype (orientedChainEquivFinsupp ω₁ x)
      (fun c a ↦ a • elementaryChain (ω₁.simplex c)) (fun _ ↦ zero_smul ℤ _)
  conv_rhs => rw [hsum]
  rw [map_sum, OrientedChain.sum_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_zsmul, OrientedChain.zsmul_apply, smul_eq_mul, orientedBoundaryMatrix_apply, mul_comm]

end SubcomplexAndMatrix

section SanityChecks

/-- Concrete boundary computation on the `1`-simplex `[0, 1]` in
`⊤ : AbstractSimplicialComplex (Fin 3)`: `∂[0, 1] = [1] - [0]`. -/
theorem orientedBoundary_top_fin_three_edge :
    orientedBoundary (⊤ : AbstractSimplicialComplex (Fin 3)) 0
        (elementaryChain
          (OrientedSimplex.ofTuple (⊤ : AbstractSimplicialComplex (Fin 3)) ![(0 : Fin 3), 1]
            (by decide) (Finset.univ_nonempty.image _))) =
      elementaryChain
        (OrientedSimplex.ofTuple (⊤ : AbstractSimplicialComplex (Fin 3))
          (fun _ : Fin 1 ↦ (1 : Fin 3)) (fun _ _ _ ↦ Fin.ext (by omega))
          (Finset.univ_nonempty.image _)) -
      elementaryChain
        (OrientedSimplex.ofTuple (⊤ : AbstractSimplicialComplex (Fin 3))
          (fun _ : Fin 1 ↦ (0 : Fin 3)) (fun _ _ _ ↦ Fin.ext (by omega))
          (Finset.univ_nonempty.image _)) :=
  orientedBoundary_elementaryChain_zero_succ (⊤ : AbstractSimplicialComplex (Fin 3))
    ![(0 : Fin 3), 1] (by decide) (Finset.univ_nonempty.image _)
    (Finset.univ_nonempty.image _) (Finset.univ_nonempty.image _)

/-- Concrete boundary computation on the `2`-simplex `[0, 1, 2]` in
`⊤ : AbstractSimplicialComplex (Fin 3)`: `∂[0, 1, 2] = [1, 2] - [0, 2] + [0, 1]`. -/
theorem orientedBoundary_top_fin_three_triangle :
    orientedBoundary (⊤ : AbstractSimplicialComplex (Fin 3)) 1
        (elementaryChain
          (OrientedSimplex.ofTuple (⊤ : AbstractSimplicialComplex (Fin 3)) id Function.injective_id
            (Finset.univ_nonempty.image _))) =
      elementaryChain
        (OrientedSimplex.ofTuple (⊤ : AbstractSimplicialComplex (Fin 3)) ![(1 : Fin 3), 2]
          (by decide) (Finset.univ_nonempty.image _)) -
      elementaryChain
        (OrientedSimplex.ofTuple (⊤ : AbstractSimplicialComplex (Fin 3)) ![(0 : Fin 3), 2]
          (by decide) (Finset.univ_nonempty.image _)) +
      elementaryChain
        (OrientedSimplex.ofTuple (⊤ : AbstractSimplicialComplex (Fin 3)) ![(0 : Fin 3), 1]
          (by decide) (Finset.univ_nonempty.image _)) := by
  have hKi : ∀ i : Fin 3,
      Finset.univ.image ((id : Fin 3 → Fin 3) ∘ i.succAbove) ∈
        (⊤ : AbstractSimplicialComplex (Fin 3)) :=
    fun _ ↦ Finset.univ_nonempty.image _
  rw [orientedBoundary_elementaryChain_ofTuple _ id Function.injective_id _ hKi, Fin.sum_univ_three]
  have hface : ∀ (i : Fin 3) (v : Fin 2 → Fin 3) (hv : Function.Injective v),
      (∀ j : Fin 2, i.succAbove j = v j) →
      OrientedSimplex.ofTuple (⊤ : AbstractSimplicialComplex (Fin 3))
        (id ∘ i.succAbove) (Function.injective_id.comp Fin.succAbove_right_injective) (hKi i) =
      OrientedSimplex.ofTuple (⊤ : AbstractSimplicialComplex (Fin 3)) v hv
        (Finset.univ_nonempty.image _) := fun i v hv h ↦
    (OrientedSimplex.ofTuple_eq_ofTuple_iff _ _ _ _ _).mpr ⟨1, Subgroup.one_mem _, funext h⟩
  rw [hface 0 ![(1 : Fin 3), 2] (by decide) (fun j ↦ by fin_cases j <;> rfl),
    hface 1 ![(0 : Fin 3), 2] (by decide) (fun j ↦ by fin_cases j <;> rfl),
    hface 2 ![(0 : Fin 3), 1] (by decide) (fun j ↦ by fin_cases j <;> rfl)]
  simp [sub_eq_add_neg]

/-- Concrete verification of `∂₀ (∂₁ [0, 1, 2]) = 0` in
`⊤ : AbstractSimplicialComplex (Fin 3)`. -/
theorem orientedBoundary_orientedBoundary_top_fin_three_triangle :
    orientedBoundary (⊤ : AbstractSimplicialComplex (Fin 3)) 0
        (orientedBoundary (⊤ : AbstractSimplicialComplex (Fin 3)) 1
          (elementaryChain
            (OrientedSimplex.ofTuple (⊤ : AbstractSimplicialComplex (Fin 3)) id
              Function.injective_id (Finset.univ_nonempty.image _)))) = 0 :=
  orientedBoundary_orientedBoundary (⊤ : AbstractSimplicialComplex (Fin 3)) 0 _

end SanityChecks

end AbstractSimplicialComplex

