module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity
public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization
public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap

import TauCeti.Data.Fin.Tuple.Sort

/-!
# Order-Free Oriented Simplicial Chains, Homology, and Contiguity Homotopy

Order-free oriented simplicial chains and homology with coefficients in an arbitrary abelian group
`G` for any `PreAbstractSimplicialComplex α`, requiring no linear order or decidable equality on
the vertex type `α`, proved under standard Lean axioms.

## Main declarations

- `PreAbstractSimplicialComplex.OrderedSimplex`, `OrderedSimplex.ofVertex`, `OrderedSimplex.face`,
  `OrderedSimplex.perm`, `PreAbstractSimplicialComplex.orientRel`,
  `PreAbstractSimplicialComplex.OrientedChain`, `PreAbstractSimplicialComplex.orientedSimplexChain`,
  `PreAbstractSimplicialComplex.liftOrientedChain`,
  `PreAbstractSimplicialComplex.orientedChain_ext`,
  `PreAbstractSimplicialComplex.orientedTupleChain`,
  `PreAbstractSimplicialComplex.orientedChainMapCoeff`.
- `PreAbstractSimplicialComplex.FaceCell`,
  `PreAbstractSimplicialComplex.orientedChainEquivFaceCell`,
  `AbstractSimplicialComplex.orientedChainEquivRealizationCell`,
  `AbstractSimplicialComplex.precomplexOrientedChainEquivOrdered`,
  `PreAbstractSimplicialComplex.OrientedPrevChain`,
  `PreAbstractSimplicialComplex.orientedBoundary`,
  `PreAbstractSimplicialComplex.orientedOutBoundary`,
  `PreAbstractSimplicialComplex.OrientedHomology`,
  `PreAbstractSimplicialComplex.orientedChainMap`,
  `PreAbstractSimplicialComplex.orientedHomologyMap`,
  `AbstractSimplicialComplex.orientedHomologyEquivSimplicialHomology`.
- `PreAbstractSimplicialComplex.AreContiguous.exists_chainHomotopy`,
  `PreAbstractSimplicialComplex.AreContiguous.orientedHomologyMap_eq`,
  `PreAbstractSimplicialComplex.SameContiguityClass.orientedHomologyMap_eq`,
  `PreAbstractSimplicialComplex.IsCone.subsingleton_orientedHomology_succ`.
- `PreAbstractSimplicialComplex.subsingleton_orientedHomology_bot_fin_three`,
  `PreAbstractSimplicialComplex.subsingleton_orientedHomology_top_fin_three_succ`,
  `PreAbstractSimplicialComplex.nontrivial_orientedHomology_hollowTriangle_fin_three_one`.

## References

* Yuto Nakajima, Takayuki Watanabe, *On the topology of the limit sets of non-autonomous
  iterated function systems*, arXiv:2510.23255 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

universe u v w z

namespace PreAbstractSimplicialComplex

/-! ### 1. Ordered simplices and order-free oriented chain groups -/

section OrderedSimplex
variable {α : Type u} {K : PreAbstractSimplicialComplex α} {q : ℕ}

/-- An ordered `q`-simplex of `K`: an injective `(q + 1)`-tuple whose finite image lies in `K`. -/
structure OrderedSimplex (K : PreAbstractSimplicialComplex α) (q : ℕ) : Type u where
  /-- The underlying `(q + 1)`-tuple of distinct vertices. -/
  toFun : Fin (q + 1) → α
  /-- Injectivity of the vertex tuple. -/
  injective' : Function.Injective toFun
  /-- Membership of the embedded finite set in `K`. -/
  map_univ_mem' : Finset.univ.map ⟨toFun, injective'⟩ ∈ K

namespace OrderedSimplex
/-- Function coercion of an `OrderedSimplex`. -/
instance instFunLike : FunLike (K.OrderedSimplex q) (Fin (q + 1)) α where
  coe s := s.toFun
  coe_injective s t h := by cases s; cases t; congr

@[simp] theorem coe_mk (v : Fin (q + 1) → α) (hv : Function.Injective v)
    (hmem : Finset.univ.map ⟨v, hv⟩ ∈ K) :
    ⇑(OrderedSimplex.mk v hv hmem : K.OrderedSimplex q) = v := by rfl

@[ext] theorem ext {s t : K.OrderedSimplex q} (h : ∀ i, s i = t i) : s = t := DFunLike.ext s t h

/-- Every `OrderedSimplex` is injective on `Fin (q + 1)`. -/
theorem injective (s : K.OrderedSimplex q) : Function.Injective s := s.injective'

/-- The underlying face of `K` spanned by `s`. -/
def faceFinset (s : K.OrderedSimplex q) : Finset α := Finset.univ.map ⟨s, s.injective⟩

theorem faceFinset_def (s : K.OrderedSimplex q) :
    s.faceFinset = Finset.univ.map ⟨s, s.injective⟩ := by rfl

@[simp, grind =] theorem mem_faceFinset (s : K.OrderedSimplex q) {x : α} :
    x ∈ s.faceFinset ↔ ∃ i, s i = x := by simp [faceFinset]

/-- The finite set spanned by `s` is a face of `K`. -/
theorem faceFinset_mem (s : K.OrderedSimplex q) : s.faceFinset ∈ K := s.map_univ_mem'

@[simp] theorem card_faceFinset (s : K.OrderedSimplex q) : s.faceFinset.card = q + 1 := by
  simp [faceFinset]

/-- Every vertex of an `OrderedSimplex` belongs to `K.vertices`. -/
theorem apply_mem_vertices (s : K.OrderedSimplex q) (i : Fin (q + 1)) : s i ∈ K.vertices :=
  mem_vertices_of_mem s.faceFinset_mem (s.mem_faceFinset.mpr ⟨i, rfl⟩)

/-- Canonical ordered `0`-simplex associated to an active vertex `u : K.vertices`. -/
def ofVertex (u : K.vertices) : K.OrderedSimplex 0 where
  toFun := fun _ ↦ u.val
  injective' _ _ _ := Subsingleton.elim (α := Fin 1) _ _
  map_univ_mem' := by
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
    rw [huniv, Finset.map_singleton]; exact u.property

@[simp, grind =] theorem ofVertex_apply (u : K.vertices) (i : Fin 1) :
    (ofVertex u : K.OrderedSimplex 0) i = u.val := by rfl

/-- The `j`-th codimension-one face of an ordered `(q + 1)`-simplex. -/
def face (s : K.OrderedSimplex (q + 1)) (j : Fin (q + 2)) : K.OrderedSimplex q where
  toFun := s ∘ j.succAbove
  injective' := s.injective.comp (Fin.strictMono_succAbove j).injective
  map_univ_mem' := (K.isRelLowerSet_faces s.faceFinset_mem).2
    (fun _ hx ↦ by obtain ⟨i, -, hix⟩ := Finset.mem_map.mp hx; exact s.mem_faceFinset.mpr ⟨_, hix⟩)
    ⟨s (j.succAbove 0), Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩

@[simp, grind =] theorem face_apply (s : K.OrderedSimplex (q + 1)) (j : Fin (q + 2))
    (i : Fin (q + 1)) : s.face j i = s (j.succAbove i) := by rfl

@[simp] theorem coe_face (s : K.OrderedSimplex (q + 1)) (j : Fin (q + 2)) :
    ⇑(s.face j) = s ∘ j.succAbove := by rfl

/-- Semisimplicial face identity on ordered simplices. -/
theorem face_face {r : ℕ} (s : K.OrderedSimplex (r + 2)) (i : Fin (r + 3)) (j : Fin (r + 2)) :
    (s.face i).face j = (s.face (i.succAbove j)).face (j.predAbove i) := by
  ext k; change s (i.succAbove (j.succAbove k)) =
    s ((i.succAbove j).succAbove ((j.predAbove i).succAbove k))
  rw [Fin.succAbove_succAbove_succAbove_predAbove]

/-- Reordering the vertices of an ordered `q`-simplex along `σ : Equiv.Perm (Fin (q + 1))`. -/
def perm (s : K.OrderedSimplex q) (σ : Equiv.Perm (Fin (q + 1))) : K.OrderedSimplex q where
  toFun := s ∘ σ
  injective' := s.injective.comp σ.injective
  map_univ_mem' := by
    have heq : Finset.univ.map ⟨s ∘ σ, s.injective.comp σ.injective⟩ = s.faceFinset := by
      ext x; simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
        Function.comp_apply, true_and, mem_faceFinset]
      exact (σ.surjective.exists (p := fun i ↦ s i = x)).symm
    exact heq ▸ s.faceFinset_mem

@[simp, grind =] theorem perm_apply (s : K.OrderedSimplex q) (σ : Equiv.Perm (Fin (q + 1)))
    (i : Fin (q + 1)) : s.perm σ i = s (σ i) := by rfl

@[simp] theorem coe_perm (s : K.OrderedSimplex q) (σ : Equiv.Perm (Fin (q + 1))) :
    ⇑(s.perm σ) = s ∘ σ := by rfl

@[simp] theorem perm_one (s : K.OrderedSimplex q) : s.perm 1 = s := by ext; rfl

theorem perm_perm (s : K.OrderedSimplex q) (σ τ : Equiv.Perm (Fin (q + 1))) :
    (s.perm σ).perm τ = s.perm (σ * τ) := by ext; rfl

@[simp] theorem faceFinset_perm (s : K.OrderedSimplex q) (σ : Equiv.Perm (Fin (q + 1))) :
    (s.perm σ).faceFinset = s.faceFinset := by
  ext x; simp only [mem_faceFinset, perm_apply]
  exact (σ.surjective.exists (p := fun i ↦ s i = x)).symm
end OrderedSimplex
end OrderedSimplex

section OrientedChain
variable {α : Type u}

section Explicit
variable (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G]

/-- Orientation submodule of `K.OrderedSimplex q →₀ G` generated by alternating permutation
relations `[s.perm σ, g] - [s, sign(σ) • g]`. -/
def orientRel (q : ℕ) : Submodule ℤ (K.OrderedSimplex q →₀ G) :=
  Submodule.span ℤ
    {x | ∃ (s : K.OrderedSimplex q) (σ : Equiv.Perm (Fin (q + 1))) (g : G),
      x = Finsupp.single (s.perm σ) g - Finsupp.single s ((Equiv.Perm.sign σ : ℤ) • g)}

theorem orientRel_def (q : ℕ) :
    K.orientRel G q = Submodule.span ℤ
      {x | ∃ (s : K.OrderedSimplex q) (σ : Equiv.Perm (Fin (q + 1))) (g : G),
        x = Finsupp.single (s.perm σ) g - Finsupp.single s ((Equiv.Perm.sign σ : ℤ) • g)} := by
  rfl
end Explicit

/-- Each alternating permutation relation lies in `orientRel`. -/
theorem sub_mem_orientRel {K : PreAbstractSimplicialComplex α} {G : Type w} [AddCommGroup G]
    {q : ℕ} (s : K.OrderedSimplex q) (σ : Equiv.Perm (Fin (q + 1))) (g : G) :
    Finsupp.single (s.perm σ) g - Finsupp.single s ((Equiv.Perm.sign σ : ℤ) • g) ∈
      K.orientRel G q := Submodule.subset_span ⟨s, σ, g, rfl⟩

section Explicit
variable (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G]

/-- The `q`-th oriented simplicial chain group `C_q(K; G)` of `K` with coefficients in `G`. -/
abbrev OrientedChain (q : ℕ) : Type (max u w) := (K.OrderedSimplex q →₀ G) ⧸ K.orientRel G q

/-- Elementary oriented `q`-chain associated to an ordered simplex `s` and coefficient `g : G`. -/
def orientedSimplexChain {q : ℕ} (s : K.OrderedSimplex q) (g : G) : K.OrientedChain G q :=
  Submodule.mkQ (K.orientRel G q) (Finsupp.single s g)

theorem orientedSimplexChain_def {q : ℕ} (s : K.OrderedSimplex q) (g : G) :
    K.orientedSimplexChain G s g = Submodule.mkQ (K.orientRel G q) (Finsupp.single s g) := by rfl

@[simp] theorem orientedSimplexChain_zero {q : ℕ} (s : K.OrderedSimplex q) :
    K.orientedSimplexChain G s 0 = 0 := by simp [orientedSimplexChain]

@[simp] theorem orientedSimplexChain_add {q : ℕ} (s : K.OrderedSimplex q) (g₁ g₂ : G) :
    K.orientedSimplexChain G s (g₁ + g₂) =
      K.orientedSimplexChain G s g₁ + K.orientedSimplexChain G s g₂ := by
  simp [orientedSimplexChain, Finsupp.single_add]

@[simp] theorem orientedSimplexChain_zsmul {q : ℕ} (s : K.OrderedSimplex q) (n : ℤ) (g : G) :
    K.orientedSimplexChain G s (n • g) = n • K.orientedSimplexChain G s g := by
  rw [orientedSimplexChain, orientedSimplexChain, ← Finsupp.smul_single, map_smul]

@[simp] theorem orientedSimplexChain_perm {q : ℕ} (s : K.OrderedSimplex q)
    (σ : Equiv.Perm (Fin (q + 1))) (g : G) :
    K.orientedSimplexChain G (s.perm σ) g =
      (Equiv.Perm.sign σ : ℤ) • K.orientedSimplexChain G s g := by
  rw [← orientedSimplexChain_zsmul, orientedSimplexChain, orientedSimplexChain, ← sub_eq_zero,
    ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact sub_mem_orientRel s σ g
end Explicit

/-- Universal property of `OrientedChain`: lift an alternating family of additive homomorphisms on
ordered simplices to a `ℤ`-linear map out of `K.OrientedChain G q`. -/
def liftOrientedChain {K : PreAbstractSimplicialComplex α} {G : Type w} [AddCommGroup G]
    {M : Type z} [AddCommGroup M] {q : ℕ} (F : K.OrderedSimplex q → G →+ M)
    (hperm : ∀ s σ g, F (s.perm σ) g = (Equiv.Perm.sign σ : ℤ) • F s g) :
    K.OrientedChain G q →ₗ[ℤ] M :=
  Submodule.liftQ (K.orientRel G q) (Finsupp.lsum ℤ fun s ↦ (F s).toIntLinearMap)
    (by
      rw [K.orientRel_def G q]
      exact Submodule.span_le.mpr fun _ ⟨s, σ, g, h⟩ ↦ by
        rw [h]; simp [map_sub, map_zsmul, hperm s σ g])

@[simp, grind =] theorem liftOrientedChain_apply {K : PreAbstractSimplicialComplex α}
    {G : Type w} [AddCommGroup G] {M : Type z} [AddCommGroup M] {q : ℕ}
    (F : K.OrderedSimplex q → G →+ M)
    (hperm : ∀ s σ g, F (s.perm σ) g = (Equiv.Perm.sign σ : ℤ) • F s g)
    (s : K.OrderedSimplex q) (g : G) :
    liftOrientedChain F hperm (K.orientedSimplexChain G s g) = F s g := by
  rw [liftOrientedChain, orientedSimplexChain, Submodule.mkQ_apply, Submodule.liftQ_apply,
    Finsupp.lsum_single]
  rfl

/-- Extensionality for `ℤ`-linear maps out of `K.OrientedChain G q` on elementary generators. -/
theorem orientedChain_ext {K : PreAbstractSimplicialComplex α} {G : Type w}
    [AddCommGroup G] {M : Type z} [AddCommGroup M] {q : ℕ}
    {f₁ f₂ : K.OrientedChain G q →ₗ[ℤ] M}
    (h : ∀ (s : K.OrderedSimplex q) (g : G),
      f₁ (K.orientedSimplexChain G s g) = f₂ (K.orientedSimplexChain G s g)) : f₁ = f₂ :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext fun s g ↦ h s g)

section Explicit
variable (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G]

/-- Oriented `q`-chain of an arbitrary `(q + 1)`-tuple `v : Fin (q + 1) → α` and coefficient `g`,
vanishing when `v` repeats a vertex or does not span a face of `K`. -/
def orientedTupleChain {q : ℕ} (v : Fin (q + 1) → α) (g : G) : K.OrientedChain G q := by
  classical
  exact if hv : Function.Injective v then
    if hmem : Finset.univ.map ⟨v, hv⟩ ∈ K then K.orientedSimplexChain G ⟨v, hv, hmem⟩ g else 0
  else 0

theorem orientedTupleChain_def {q : ℕ} (v : Fin (q + 1) → α) (g : G) :
    K.orientedTupleChain G v g = by
      classical
      exact if hv : Function.Injective v then
        if hmem : Finset.univ.map ⟨v, hv⟩ ∈ K then K.orientedSimplexChain G ⟨v, hv, hmem⟩ g else 0
      else 0 := by rfl

@[simp] theorem orientedTupleChain_coe_orderedSimplex {q : ℕ} (s : K.OrderedSimplex q) (g : G) :
    K.orientedTupleChain G s g = K.orientedSimplexChain G s g := by
  classical rw [orientedTupleChain]; split_ifs with hv hmem
  exacts [by congr 1, False.elim (hmem s.map_univ_mem'), False.elim (hv s.injective)]
end Explicit

@[simp] theorem orientedTupleChain_of_not_injective {K : PreAbstractSimplicialComplex α}
    {G : Type w} [AddCommGroup G] {q : ℕ} {v : Fin (q + 1) → α} (hv : ¬ Function.Injective v)
    (g : G) : K.orientedTupleChain G v g = 0 := by
  classical simp [orientedTupleChain, hv]

theorem orientedTupleChain_of_map_notMem {K : PreAbstractSimplicialComplex α} {G : Type w}
    [AddCommGroup G] {q : ℕ} {v : Fin (q + 1) → α} (hv : Function.Injective v)
    (hmem : Finset.univ.map ⟨v, hv⟩ ∉ K) (g : G) : K.orientedTupleChain G v g = 0 := by
  classical simp [orientedTupleChain, hv, hmem]

@[simp] theorem orientedTupleChain_of_image_notMem [DecidableEq α]
    {K : PreAbstractSimplicialComplex α} {G : Type w} [AddCommGroup G] {q : ℕ}
    {v : Fin (q + 1) → α} (hmem : Finset.univ.image v ∉ K) (g : G) :
    K.orientedTupleChain G v g = 0 := by
  by_cases hv : Function.Injective v
  · exact orientedTupleChain_of_map_notMem hv
      (fun hm ↦ hmem ((Finset.map_eq_image ⟨v, hv⟩ Finset.univ) ▸ hm)) g
  · exact orientedTupleChain_of_not_injective hv g

section Explicit
variable (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G]

@[simp] theorem orientedTupleChain_zero {q : ℕ} (v : Fin (q + 1) → α) :
    K.orientedTupleChain G v 0 = 0 := by
  classical rw [orientedTupleChain]; split_ifs <;> simp

@[simp] theorem orientedTupleChain_add {q : ℕ} (v : Fin (q + 1) → α) (g₁ g₂ : G) :
    K.orientedTupleChain G v (g₁ + g₂) =
      K.orientedTupleChain G v g₁ + K.orientedTupleChain G v g₂ := by
  classical rw [orientedTupleChain, orientedTupleChain, orientedTupleChain]; split_ifs <;> simp

@[simp] theorem orientedTupleChain_zsmul {q : ℕ} (v : Fin (q + 1) → α) (n : ℤ) (g : G) :
    K.orientedTupleChain G v (n • g) = n • K.orientedTupleChain G v g := by
  classical rw [orientedTupleChain, orientedTupleChain]; split_ifs <;> simp

@[simp] theorem orientedTupleChain_neg {q : ℕ} (v : Fin (q + 1) → α) (g : G) :
    K.orientedTupleChain G v (-g) = -K.orientedTupleChain G v g := by
  simpa using K.orientedTupleChain_zsmul G v (-1 : ℤ) g

/-- Permuting the vertices of a tuple multiplies its oriented chain by the permutation sign. -/
theorem orientedTupleChain_perm {q : ℕ} (v : Fin (q + 1) → α) (σ : Equiv.Perm (Fin (q + 1)))
    (g : G) :
    K.orientedTupleChain G (v ∘ σ) g = (Equiv.Perm.sign σ : ℤ) • K.orientedTupleChain G v g := by
  classical
  by_cases hv : Function.Injective v
  · have hvσ : Function.Injective (v ∘ σ) := hv.comp σ.injective
    have hmap : Finset.univ.map ⟨v ∘ σ, hvσ⟩ = Finset.univ.map ⟨v, hv⟩ := by
      ext x; simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
        Function.comp_apply, true_and]
      exact (σ.surjective.exists (p := fun i ↦ v i = x)).symm
    by_cases hmem : Finset.univ.map ⟨v, hv⟩ ∈ K
    · let s : K.OrderedSimplex q := ⟨v, hv, hmem⟩
      change K.orientedTupleChain G (s.perm σ) g =
        (Equiv.Perm.sign σ : ℤ) • K.orientedTupleChain G s g
      rw [orientedTupleChain_coe_orderedSimplex, orientedTupleChain_coe_orderedSimplex,
        orientedSimplexChain_perm]
    · rw [orientedTupleChain_of_map_notMem hvσ (hmap ▸ hmem),
        orientedTupleChain_of_map_notMem hv hmem, smul_zero]
  · have hvσ : ¬ Function.Injective (v ∘ σ) := fun h ↦ hv fun _ _ hij ↦
      σ.symm.injective (h (by simp [hij]))
    rw [orientedTupleChain_of_not_injective hvσ, orientedTupleChain_of_not_injective hv, smul_zero]
end Explicit

section Coeff
variable (K : PreAbstractSimplicialComplex α)

/-- Coefficient pushforward on oriented chains along `φ : G →+ H`. -/
def orientedChainMapCoeff {G : Type w} {H : Type z} [AddCommGroup G] [AddCommGroup H]
    (φ : G →+ H) (q : ℕ) : K.OrientedChain G q →ₗ[ℤ] K.OrientedChain H q :=
  liftOrientedChain
    (fun s ↦ AddMonoidHom.mk' (fun g ↦ K.orientedSimplexChain H s (φ g))
      fun a b ↦ by rw [map_add, orientedSimplexChain_add])
    (fun s σ g ↦ orientedSimplexChain_perm K H s σ (φ g))

@[simp] theorem orientedChainMapCoeff_orientedSimplexChain {G : Type w} {H : Type z}
    [AddCommGroup G] [AddCommGroup H] (φ : G →+ H) {q : ℕ} (s : K.OrderedSimplex q) (g : G) :
    K.orientedChainMapCoeff φ q (K.orientedSimplexChain G s g) =
      K.orientedSimplexChain H s (φ g) := liftOrientedChain_apply _ _ s g

@[simp] theorem orientedChainMapCoeff_orientedTupleChain {G : Type w} {H : Type z}
    [AddCommGroup G] [AddCommGroup H] (φ : G →+ H) {q : ℕ} (v : Fin (q + 1) → α) (g : G) :
    K.orientedChainMapCoeff φ q (K.orientedTupleChain G v g) =
      K.orientedTupleChain H v (φ g) := by
  classical rw [orientedTupleChain, orientedTupleChain]; split_ifs with hv hmem
  exacts [K.orientedChainMapCoeff_orientedSimplexChain φ ⟨v, hv, hmem⟩ g, by simp, by simp]
end Coeff
end OrientedChain

/-! ### 2. Linear-order chain bridge, oriented boundary, homology, and functoriality -/

/-- The `q`-dimensional faces of `K`, i.e., faces `σ ∈ K` of cardinality `q + 1`. -/
abbrev FaceCell {α : Type u} (K : PreAbstractSimplicialComplex α) (q : ℕ) : Type u :=
  {σ : TauCeti.SetLike.Face K // σ.val.card = q + 1}

section LinearOrderChainBridge
variable {α : Type u} [LinearOrder α]

private def toFaceCell {K : PreAbstractSimplicialComplex α} {q : ℕ} (s : K.OrderedSimplex q) :
    K.FaceCell q := ⟨⟨s.faceFinset, s.faceFinset_mem⟩, s.card_faceFinset⟩

private def ofFaceCell {K : PreAbstractSimplicialComplex α} {q : ℕ} (c : K.FaceCell q) :
    K.OrderedSimplex q where
  toFun := c.val.val.orderEmbOfFin c.property
  injective' := (c.val.val.orderEmbOfFin c.property).injective
  map_univ_mem' := by
    rw [Finset.map_eq_image]; exact
        (Finset.image_orderEmbOfFin_univ c.val.val c.property).symm ▸ c.val.property

private def orientSign {K : PreAbstractSimplicialComplex α} {q : ℕ} (s : K.OrderedSimplex q) : ℤ :=
  (Equiv.Perm.sign (Tuple.sort s) : ℤ)

private theorem comp_sort_eq_orderEmbOfFin_toFaceCell {K : PreAbstractSimplicialComplex α} {q : ℕ}
    (s : K.OrderedSimplex q) :
    s ∘ Tuple.sort s = (toFaceCell s).val.val.orderEmbOfFin (toFaceCell s).property :=
  Finset.orderEmbOfFin_unique (toFaceCell s).property
    (fun _ ↦ s.mem_faceFinset.mpr ⟨_, rfl⟩) (Tuple.strictMono_comp_sort s.injective)

private theorem orientSign_perm {K : PreAbstractSimplicialComplex α} {q : ℕ}
    (s : K.OrderedSimplex q) (σ : Equiv.Perm (Fin (q + 1))) :
    orientSign (s.perm σ) = (Equiv.Perm.sign σ : ℤ) * orientSign s := by
  have h₁ := comp_sort_eq_orderEmbOfFin_toFaceCell (s.perm σ)
  have h₂ := comp_sort_eq_orderEmbOfFin_toFaceCell s
  have hcell : toFaceCell (s.perm σ) = toFaceCell s :=
    Subtype.ext (Subtype.ext (s.faceFinset_perm σ))
  rw [hcell] at h₁
  have hsort : Tuple.sort (s.perm σ) = σ⁻¹ * Tuple.sort s :=
    eq_inv_mul_iff_mul_eq.mpr (Equiv.ext fun i ↦ s.injective (congrFun (h₁.trans h₂.symm) i))
  change (Equiv.Perm.sign (Tuple.sort (s.perm σ)) : ℤ) = _
  rw [hsort, map_mul, map_inv, Int.units_inv_eq_self, Units.val_mul]; rfl

private def toFaceCellHom (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G]
    (q : ℕ) : K.OrientedChain G q →ₗ[ℤ] (K.FaceCell q →₀ G) :=
  liftOrientedChain
    (fun s ↦ AddMonoidHom.mk' (fun g ↦ Finsupp.single (toFaceCell s) (orientSign s • g))
      fun a b ↦ by rw [smul_add, Finsupp.single_add])
    (fun s σ g ↦ by
      have hcell : toFaceCell (s.perm σ) = toFaceCell s :=
        Subtype.ext (Subtype.ext (s.faceFinset_perm σ))
      change Finsupp.single (toFaceCell (s.perm σ)) (orientSign (s.perm σ) • g) =
        (Equiv.Perm.sign σ : ℤ) • Finsupp.single (toFaceCell s) (orientSign s • g)
      rw [hcell, orientSign_perm, mul_smul, Finsupp.smul_single])

/-- Canonical `ℤ`-linear isomorphism between `K.OrientedChain G q` and finitely supported
functions on `K.FaceCell q` when `α` carries a linear order. -/
def orientedChainEquivFaceCell (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G]
    (q : ℕ) : K.OrientedChain G q ≃ₗ[ℤ] (K.FaceCell q →₀ G) :=
  LinearEquiv.ofLinearMap
    (toFaceCellHom K G q)
    (Finsupp.lsum ℤ fun c : K.FaceCell q ↦
      { toFun := fun g ↦ K.orientedSimplexChain G (ofFaceCell c) g
        map_add' := K.orientedSimplexChain_add G _
        map_smul' := K.orientedSimplexChain_zsmul G _ })
    (Finsupp.lhom_ext fun c g ↦ by
      have htc : toFaceCell (ofFaceCell c) = c := Subtype.ext (Subtype.ext (by
        change (ofFaceCell c).faceFinset = c.val.val
        rw [(ofFaceCell c).faceFinset_def, Finset.map_eq_image]
        exact Finset.image_orderEmbOfFin_univ c.val.val c.property))
      have hos : orientSign (ofFaceCell c) = 1 := by
        have h := comp_sort_eq_orderEmbOfFin_toFaceCell (ofFaceCell c); rw [htc] at h
        have hsort : Tuple.sort (ofFaceCell c) = 1 :=
          Equiv.ext fun i ↦ (c.val.val.orderEmbOfFin c.property).injective (congrFun h i)
        simp [orientSign, hsort]
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsum_single, LinearMap.coe_mk,
        AddHom.coe_mk, toFaceCellHom, liftOrientedChain_apply, AddMonoidHom.mk'_apply, htc, hos,
        one_smul])
    (orientedChain_ext fun s g ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toFaceCellHom, liftOrientedChain_apply,
        AddMonoidHom.mk'_apply, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk,
        orientedSimplexChain_zsmul]
      have hp : (ofFaceCell (toFaceCell s)).perm (Tuple.sort s)⁻¹ = s := by
        ext i; change (toFaceCell s).val.val.orderEmbOfFin (toFaceCell s).property
            ((Tuple.sort s)⁻¹ i) = s i
        rw [← congrFun (comp_sort_eq_orderEmbOfFin_toFaceCell s) ((Tuple.sort s)⁻¹ i)]; simp
      have hperm := K.orientedSimplexChain_perm G (ofFaceCell (toFaceCell s)) (Tuple.sort s)⁻¹ g
      rw [hp, map_inv, Int.units_inv_eq_self] at hperm; exact hperm.symm)

/-- Evaluation of `orientedChainEquivFaceCell` on an elementary generator `orientedSimplexChain`. -/
theorem orientedChainEquivFaceCell_orientedSimplexChain (K : PreAbstractSimplicialComplex α)
    (G : Type w) [AddCommGroup G] {q : ℕ} (s : K.OrderedSimplex q) (g : G) :
    K.orientedChainEquivFaceCell G q (K.orientedSimplexChain G s g) =
      Finsupp.single ⟨⟨s.faceFinset, s.faceFinset_mem⟩, s.card_faceFinset⟩
        ((Equiv.Perm.sign (Tuple.sort s) : ℤ) • g) := by
  rw [orientedChainEquivFaceCell, LinearEquiv.coe_ofLinearMap, toFaceCellHom,
    liftOrientedChain_apply]
  rfl

@[simp] theorem orientedChainEquivFaceCell_symm_single (K : PreAbstractSimplicialComplex α)
    (G : Type w) [AddCommGroup G] {q : ℕ} (c : K.FaceCell q) (g : G) :
    (K.orientedChainEquivFaceCell G q).symm (Finsupp.single c g) =
      K.orientedTupleChain G (c.val.val.orderEmbOfFin c.property) g := by
  change (Finsupp.lsum ℤ _ : _ →ₗ[ℤ] _) (Finsupp.single c g) = _
  rw [Finsupp.lsum_single]; exact (K.orientedTupleChain_coe_orderedSimplex G (ofFaceCell c) g).symm

@[simp] theorem orientedChainEquivFaceCell_orientedTupleChain_orderEmbOfFin
    (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G] {q : ℕ}
    (c : K.FaceCell q) (g : G) :
    K.orientedChainEquivFaceCell G q (K.orientedTupleChain G
        (c.val.val.orderEmbOfFin c.property) g) =
      Finsupp.single c g := by
  rw [← K.orientedChainEquivFaceCell_symm_single G c g, LinearEquiv.apply_symm_apply]
end LinearOrderChainBridge

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex
section ChainBridge
variable {α : Type u} [LinearOrder α] (K : AbstractSimplicialComplex α)

/-- Canonical `ℤ`-linear isomorphism between `K.toPreAbstractSimplicialComplex.OrientedChain G q`
and `K.RealizationCell q →₀ G` when `α` carries a linear order. -/
def orientedChainEquivRealizationCell (G : Type w) [AddCommGroup G] (q : ℕ) :
    K.toPreAbstractSimplicialComplex.OrientedChain G q ≃ₗ[ℤ] (K.RealizationCell q →₀ G) :=
  K.toPreAbstractSimplicialComplex.orientedChainEquivFaceCell G q

/-- Canonical `ℤ`-linear isomorphism between `OrientedChain ℤ q` and
`TauCeti.OrderedSimplicialChain K ℤ q` when `α` carries a linear order. -/
def precomplexOrientedChainEquivOrdered (q : ℕ) :
    K.toPreAbstractSimplicialComplex.OrientedChain ℤ q ≃ₗ[ℤ]
      TauCeti.OrderedSimplicialChain K ℤ q := K.orientedChainEquivRealizationCell ℤ q

@[simp] theorem precomplexOrientedChainEquivOrdered_orientedTupleChain {q : ℕ}
    (v : Fin (q + 1) → α) :
    K.precomplexOrientedChainEquivOrdered q
        (K.toPreAbstractSimplicialComplex.orientedTupleChain ℤ v 1) =
      TauCeti.OrderedSimplicialChain.tupleChain ℤ v := by
  by_cases hv : Function.Injective v
  · by_cases hmem : Finset.univ.map ⟨v, hv⟩ ∈ K.toPreAbstractSimplicialComplex
    · let s : K.toPreAbstractSimplicialComplex.OrderedSimplex q := ⟨v, hv, hmem⟩
      let c : K.RealizationCell q := ⟨⟨s.faceFinset, s.faceFinset_mem⟩, s.card_faceFinset⟩
      have h1 : v ∘ Tuple.sort v = c.val.val.orderEmbOfFin c.property :=
        Finset.orderEmbOfFin_unique c.property (fun _ ↦ s.mem_faceFinset.mpr ⟨_, rfl⟩)
          (Tuple.strictMono_comp_sort hv)
      have h2 : (c.vertexEmbedding : Fin (q + 1) → α) = c.val.val.orderEmbOfFin c.property :=
        Finset.orderEmbOfFin_unique c.property c.vertexEmbedding_mem c.strictMono_vertexEmbedding
      have hsort : v ∘ Tuple.sort v = c.vertexEmbedding := h1.trans h2.symm
      have hs : v = c.vertexEmbedding ∘ ⇑((Tuple.sort v)⁻¹) := by
        ext i; rw [Function.comp_apply, ← congrFun hsort ((Tuple.sort v)⁻¹ i)]; simp
      change K.toPreAbstractSimplicialComplex.orientedChainEquivFaceCell ℤ q
          (K.toPreAbstractSimplicialComplex.orientedTupleChain ℤ s 1) = _
      rw [PreAbstractSimplicialComplex.orientedTupleChain_coe_orderedSimplex,
        PreAbstractSimplicialComplex.orientedChainEquivFaceCell_orientedSimplexChain,
        hs, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, map_inv,
        Int.units_inv_eq_self, Units.smul_def, Finsupp.smul_single, smul_eq_mul, smul_eq_mul]
      rfl
    · have himg : Finset.univ.image v ∉ K := fun hm ↦
        hmem ((Finset.map_eq_image ⟨v, hv⟩ Finset.univ) ▸ hm)
      rw [PreAbstractSimplicialComplex.orientedTupleChain_of_map_notMem hv hmem, map_zero,
        TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_image_notMem himg]
  · rw [PreAbstractSimplicialComplex.orientedTupleChain_of_not_injective hv, map_zero,
      TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hv]
end ChainBridge
end AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex
section BoundaryAndHomology
variable {α : Type u} {β : Type v} {γ : Type z}

private def extendToASC (K : PreAbstractSimplicialComplex α) : AbstractSimplicialComplex α where
  faces := K.faces ∪ {σ | ∃ x : α, σ = {x}}
  isRelLowerSet_faces := fun σ hσ ↦ by
    rcases hσ with hK | ⟨x, rfl⟩
    · exact ⟨(K.isRelLowerSet_faces hK).1,
        fun τ hτ hne ↦ Or.inl ((K.isRelLowerSet_faces hK).2 hτ hne)⟩
    · refine ⟨Finset.singleton_nonempty x, fun τ hτ hne ↦ Or.inr ⟨x, ?_⟩⟩
      obtain ⟨y, hy⟩ := hne
      exact Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_singleton.mp (hτ hy) ▸ hy, fun z hz ↦ Finset.mem_singleton.mp (hτ hz)⟩
  singleton_mem x := Or.inr ⟨x, rfl⟩

private def chainToExtendOrdered [LinearOrder α] (K : PreAbstractSimplicialComplex α) (q : ℕ) :
    K.OrientedChain ℤ q →ₗ[ℤ] TauCeti.OrderedSimplicialChain (extendToASC K) ℤ q :=
  (Finsupp.lmapDomain (α := K.FaceCell q) (α' := (extendToASC K).RealizationCell q) ℤ ℤ
      fun c ↦ ⟨⟨c.val.val, Or.inl c.val.property⟩, c.property⟩).comp
    (K.orientedChainEquivFaceCell ℤ q).toLinearMap

private theorem chainToExtendOrdered_injective [LinearOrder α] (K : PreAbstractSimplicialComplex α)
    (q : ℕ) : Function.Injective (chainToExtendOrdered K q) :=
  (Finsupp.mapDomain_injective (α := K.FaceCell q)
      (β := (extendToASC K).RealizationCell q) fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun d :
        (extendToASC K).RealizationCell q ↦ d.val.val) h))).comp
    (K.orientedChainEquivFaceCell ℤ q).injective

private theorem chainToExtendOrdered_orientedTupleChain [LinearOrder α]
    {K : PreAbstractSimplicialComplex α} {q : ℕ} {v : Fin (q + 1) → α}
    (hv : ∃ σ ∈ K, ∀ i, v i ∈ σ) :
    chainToExtendOrdered K q (K.orientedTupleChain ℤ v 1) =
      TauCeti.OrderedSimplicialChain.tupleChain ℤ v := by
  obtain ⟨σ, hσ, hvσ⟩ := hv
  by_cases hinj : Function.Injective v
  · have hmem : Finset.univ.map ⟨v, hinj⟩ ∈ K := (K.isRelLowerSet_faces hσ).2
      (fun _ hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx; exact hvσ i)
      ⟨v 0, Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
    let s : K.OrderedSimplex q := ⟨v, hinj, hmem⟩
    let sE : (extendToASC K).toPreAbstractSimplicialComplex.OrderedSimplex q :=
      ⟨v, hinj, Or.inl hmem⟩
    rw [← (extendToASC K).precomplexOrientedChainEquivOrdered_orientedTupleChain v]
    change chainToExtendOrdered K q (K.orientedTupleChain ℤ s 1) =
      (extendToASC K).precomplexOrientedChainEquivOrdered q
        ((extendToASC K).toPreAbstractSimplicialComplex.orientedTupleChain ℤ sE 1)
    rw [orientedTupleChain_coe_orderedSimplex, orientedTupleChain_coe_orderedSimplex]
    simp only [chainToExtendOrdered,
      AbstractSimplicialComplex.precomplexOrientedChainEquivOrdered,
      AbstractSimplicialComplex.orientedChainEquivRealizationCell, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, orientedChainEquivFaceCell_orientedSimplexChain,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [orientedChainEquivFaceCell_orientedSimplexChain
      (K := (extendToASC K).toPreAbstractSimplicialComplex) ℤ sE 1]
    rfl
  · rw [orientedTupleChain_of_not_injective hinj, map_zero,
      TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj]

/-- Target module family for the outgoing oriented boundary in degree `q`. -/
abbrev OrientedPrevChain (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G] :
    ℕ → Type (max u w)
  | 0 => PUnit.{max u w + 1}
  | q + 1 => K.OrientedChain G q

/-- Additive group structure on `K.OrientedPrevChain G q`. -/
instance instAddCommGroupOrientedPrevChain (K : PreAbstractSimplicialComplex α) (G : Type w)
    [AddCommGroup G] : (q : ℕ) → AddCommGroup (K.OrientedPrevChain G q)
  | 0 => inferInstance
  | _ + 1 => inferInstance

/-- `ℤ`-module structure on `K.OrientedPrevChain G q`. -/
instance instModuleIntOrientedPrevChain (K : PreAbstractSimplicialComplex α) (G : Type w)
    [AddCommGroup G] : (q : ℕ) → Module ℤ (K.OrientedPrevChain G q)
  | 0 => inferInstance
  | _ + 1 => inferInstance

/-- The oriented simplicial boundary homomorphism `∂_q : C_{q+1}(K; G) → C_q(K; G)`. -/
def orientedBoundary (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G] (q : ℕ) :
    K.OrientedChain G (q + 1) →ₗ[ℤ] K.OrientedChain G q :=
  liftOrientedChain
    (fun s ↦ AddMonoidHom.mk'
      (fun g ↦ ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) • K.orientedSimplexChain G (s.face j) g)
      fun a b ↦ by simp [smul_add, Finset.sum_add_distrib])
    (fun s σ g ↦ by
      have hInt :
          (∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) • K.orientedSimplexChain ℤ ((s.perm σ).face j) 1) =
            (Equiv.Perm.sign σ : ℤ) •
              ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) • K.orientedSimplexChain ℤ (s.face j) 1 := by
        let _ : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
        apply chainToExtendOrdered_injective K q
        have hsE : Finset.univ.image s ∈ extendToASC K :=
          (Finset.map_eq_image ⟨s, s.injective⟩ Finset.univ) ▸ Or.inl s.faceFinset_mem
        have hsσE : Finset.univ.image (s ∘ σ) ∈ extendToASC K := by
          have heq : Finset.univ.image (s ∘ σ) = (s.perm σ).faceFinset :=
            (Finset.map_eq_image ⟨s.perm σ, (s.perm σ).injective⟩ Finset.univ).symm
          rw [heq, s.faceFinset_perm]; exact Or.inl s.faceFinset_mem
        have eval_t : ∀ (t : K.OrderedSimplex (q + 1)) (j : Fin (q + 2)),
            chainToExtendOrdered K q (K.orientedSimplexChain ℤ (t.face j) 1) =
              TauCeti.OrderedSimplicialChain.tupleChain (K := extendToASC K) ℤ
                (t ∘ j.succAbove) := fun t j ↦ by
          rw [← orientedTupleChain_coe_orderedSimplex, OrderedSimplex.coe_face]
          exact chainToExtendOrdered_orientedTupleChain ⟨t.faceFinset, t.faceFinset_mem,
            fun i ↦ t.mem_faceFinset.mpr ⟨j.succAbove i, rfl⟩⟩
        simp only [map_sum, map_zsmul, eval_t, OrderedSimplex.coe_perm]
        rw [← TauCeti.OrderedSimplicialChain.boundary_tupleChain hsσE,
          ← TauCeti.OrderedSimplicialChain.boundary_tupleChain hsE,
          TauCeti.OrderedSimplicialChain.tupleChain_comp_perm, Units.smul_def, map_zsmul]
      let φ : ℤ →+ G := AddMonoidHom.mk' (fun n ↦ n • g) fun a b ↦ add_smul a b g
      simpa [φ, map_sum, map_zsmul] using congrArg (K.orientedChainMapCoeff φ q) hInt)

@[simp] theorem orientedBoundary_orientedSimplexChain (K : PreAbstractSimplicialComplex α)
    (G : Type w) [AddCommGroup G] {q : ℕ} (s : K.OrderedSimplex (q + 1)) (g : G) :
    K.orientedBoundary G q (K.orientedSimplexChain G s g) =
      ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) • K.orientedSimplexChain G (s.face j) g :=
  liftOrientedChain_apply _ _ s g

/-- Alternating deleted-vertex boundary formula for any tuple contained in a face of `K`,
including degenerate tuples with repeated vertices. -/
theorem orientedBoundary_orientedTupleChain_of_forall_mem {K : PreAbstractSimplicialComplex α}
    (G : Type w) [AddCommGroup G] {q : ℕ} {v : Fin (q + 2) → α} (hv : ∃ σ ∈ K, ∀ i, v i ∈ σ)
    (g : G) :
    K.orientedBoundary G q (K.orientedTupleChain G v g) =
      ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) • K.orientedTupleChain G (v ∘ j.succAbove) g := by
  obtain ⟨σ, hσ, hvσ⟩ := hv
  have hInt : K.orientedBoundary ℤ q (K.orientedTupleChain ℤ v 1) =
      ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) • K.orientedTupleChain ℤ (v ∘ j.succAbove) 1 := by
    let _ : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
    apply chainToExtendOrdered_injective K q
    have hvE : Finset.univ.image v ∈ extendToASC K := Or.inl <| (K.isRelLowerSet_faces hσ).2
      (fun _ hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hvσ i)
      ⟨v 0, Finset.mem_image_of_mem v (Finset.mem_univ 0)⟩
    have hL : chainToExtendOrdered K q (K.orientedBoundary ℤ q (K.orientedTupleChain ℤ v 1)) =
        TauCeti.OrderedSimplicialChain.boundary ℤ q
          (TauCeti.OrderedSimplicialChain.tupleChain ℤ v) := by
      by_cases hinj : Function.Injective v
      · have hmap : Finset.univ.map ⟨v, hinj⟩ ∈ K := (K.isRelLowerSet_faces hσ).2
          (fun _ hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx; exact hvσ i)
          ⟨v 0, Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
        let s : K.OrderedSimplex (q + 1) := ⟨v, hinj, hmap⟩
        change chainToExtendOrdered K q (K.orientedBoundary ℤ q (K.orientedTupleChain ℤ s 1)) = _
        rw [orientedTupleChain_coe_orderedSimplex, orientedBoundary_orientedSimplexChain,
          map_sum, TauCeti.OrderedSimplicialChain.boundary_tupleChain hvE]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_zsmul, ← orientedTupleChain_coe_orderedSimplex, OrderedSimplex.coe_face]
        exact congrArg ((-1 : ℤ) ^ (j : ℕ) • ·) (chainToExtendOrdered_orientedTupleChain
          (v := v ∘ j.succAbove) ⟨σ, hσ, fun i ↦ hvσ (j.succAbove i)⟩)
      · rw [orientedTupleChain_of_not_injective hinj, map_zero, map_zero,
          TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj, map_zero]
    rw [hL, TauCeti.OrderedSimplicialChain.boundary_tupleChain hvE, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul]
    exact congrArg ((-1 : ℤ) ^ (j : ℕ) • ·) (chainToExtendOrdered_orientedTupleChain
      (v := v ∘ j.succAbove) ⟨σ, hσ, fun i ↦ hvσ (j.succAbove i)⟩).symm
  let φ : ℤ →+ G := AddMonoidHom.mk' (fun n ↦ n • g) fun a b ↦ add_smul a b g
  have hcomm : (K.orientedChainMapCoeff φ q).comp (K.orientedBoundary ℤ q) =
      (K.orientedBoundary G q).comp (K.orientedChainMapCoeff φ (q + 1)) :=
    orientedChain_ext fun s n ↦ by
      simp only [LinearMap.comp_apply, orientedBoundary_orientedSimplexChain,
        orientedChainMapCoeff_orientedSimplexChain, map_sum, map_zsmul, Finset.smul_sum, φ,
        AddMonoidHom.mk'_apply, orientedSimplexChain_zsmul]
      exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ n _
  have hc := LinearMap.congr_fun hcomm (K.orientedTupleChain ℤ v 1)
  simp only [LinearMap.comp_apply, orientedChainMapCoeff_orientedTupleChain] at hc
  have hφ := congrArg (K.orientedChainMapCoeff φ q) hInt
  rw [hc] at hφ; simpa [φ, map_sum, map_zsmul] using hφ

/-- Alternating boundary formula for any tuple whose image is a face of `K`. -/
theorem orientedBoundary_orientedTupleChain [DecidableEq α] {K : PreAbstractSimplicialComplex α}
    (G : Type w) [AddCommGroup G] {q : ℕ} {v : Fin (q + 2) → α} (hv : Finset.univ.image v ∈ K)
    (g : G) :
    K.orientedBoundary G q (K.orientedTupleChain G v g) =
      ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) • K.orientedTupleChain G (v ∘ j.succAbove) g :=
  orientedBoundary_orientedTupleChain_of_forall_mem G
    ⟨Finset.univ.image v, hv, fun i ↦ Finset.mem_image_of_mem v (Finset.mem_univ i)⟩ g

/-- The composition `∂_q ∘ ∂_{q+1}` of consecutive oriented boundaries vanishes. -/
@[simp, grind =] theorem orientedBoundary_comp_orientedBoundary
    (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G] (q : ℕ) :
    (K.orientedBoundary G q).comp (K.orientedBoundary G (q + 1)) = 0 :=
  orientedChain_ext fun s g ↦ by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, orientedBoundary_orientedSimplexChain,
      map_sum, map_zsmul]
    refine TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
      (fun i j ↦ K.orientedSimplexChain G ((s.face i).face j) g) (fun i j hij ↦ ?_)
    congr 1
    simpa [Fin.succAbove_castSucc_of_le i j hij, Fin.predAbove_castSucc_of_le j i hij] using
      (s.face_face i.castSucc j).symm

@[simp] theorem orientedBoundary_apply_orientedBoundary (K : PreAbstractSimplicialComplex α)
    (G : Type w) [AddCommGroup G] (q : ℕ) (x : K.OrientedChain G (q + 2)) :
    K.orientedBoundary G q (K.orientedBoundary G (q + 1) x) = 0 :=
  LinearMap.congr_fun (K.orientedBoundary_comp_orientedBoundary G q) x

/-- Outgoing oriented boundary `∂_q^{\mathrm{out}}`: `0` at `0`, `orientedBoundary G r` at `r+1`. -/
def orientedOutBoundary (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G] :
    (q : ℕ) → K.OrientedChain G q →ₗ[ℤ] K.OrientedPrevChain G q
  | 0 => 0
  | r + 1 => K.orientedBoundary G r

theorem orientedOutBoundary_def (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G]
    (q : ℕ) :
    K.orientedOutBoundary G q = match q with | 0 => 0 | r + 1 => K.orientedBoundary G r := by rfl

@[simp, grind =] theorem orientedOutBoundary_zero (K : PreAbstractSimplicialComplex α)
    (G : Type w) [AddCommGroup G] : K.orientedOutBoundary G 0 = 0 := by rfl

@[simp, grind =] theorem orientedOutBoundary_succ (K : PreAbstractSimplicialComplex α)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    K.orientedOutBoundary G (q + 1) = K.orientedBoundary G q := by rfl

@[simp, grind =] theorem orientedOutBoundary_comp_orientedBoundary
    (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G] :
    (q : ℕ) → (K.orientedOutBoundary G q).comp (K.orientedBoundary G q) = 0
  | 0 => by apply LinearMap.ext; intro; rfl
  | q + 1 => K.orientedBoundary_comp_orientedBoundary G q

/-- Every boundary in degree `q` is an outgoing `q`-cycle. -/
theorem orientedBoundary_le_ker_orientedOutBoundary (K : PreAbstractSimplicialComplex α)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    LinearMap.range (K.orientedBoundary G q) ≤ LinearMap.ker (K.orientedOutBoundary G q) :=
  LinearMap.range_le_ker_iff.mpr (K.orientedOutBoundary_comp_orientedBoundary G q)

/-- The `q`-th oriented simplicial homology group `H_q(K; G)` of `K` with coefficients in `G`. -/
abbrev OrientedHomology (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G]
    (q : ℕ) : Type (max u w) :=
  LinearMap.ker (K.orientedOutBoundary G q) ⧸
    (LinearMap.range (K.orientedBoundary G q)).comap
      (LinearMap.ker (K.orientedOutBoundary G q)).subtype

/-- Induced chain homomorphism `f_# : C_q(K; G) → C_q(L; G)` of a simplicial map `f : K → L`. -/
def orientedChainMap [DecidableEq β] {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} (f : SimplicialMap K L) (G : Type w) [AddCommGroup G]
    (q : ℕ) : K.OrientedChain G q →ₗ[ℤ] L.OrientedChain G q :=
  liftOrientedChain
    (fun s ↦ AddMonoidHom.mk' (fun g ↦ L.orientedTupleChain G (f ∘ s) g)
      (L.orientedTupleChain_add G _))
    (fun s σ g ↦ L.orientedTupleChain_perm G (f ∘ s) σ g)

@[simp] theorem orientedChainMap_orientedSimplexChain [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (f : SimplicialMap K L) (G : Type w) [AddCommGroup G] {q : ℕ} (s : K.OrderedSimplex q)
    (g : G) :
    orientedChainMap f G q (K.orientedSimplexChain G s g) = L.orientedTupleChain G (f ∘ s) g :=
  liftOrientedChain_apply _ _ s g

/-- Evaluation of `orientedChainMap` on any tuple supported inside a single face of `K`. -/
theorem orientedChainMap_orientedTupleChain_of_forall_mem [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (f : SimplicialMap K L) (G : Type w) [AddCommGroup G] {q : ℕ} {v : Fin (q + 1) → α}
    (hv : ∃ σ ∈ K, ∀ i, v i ∈ σ) (g : G) :
    orientedChainMap f G q (K.orientedTupleChain G v g) = L.orientedTupleChain G (f ∘ v) g := by
  obtain ⟨σ, hσ, hvσ⟩ := hv
  by_cases hinj : Function.Injective v
  · have hmem : Finset.univ.map ⟨v, hinj⟩ ∈ K := (K.isRelLowerSet_faces hσ).2
      (fun _ hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx; exact hvσ i)
      ⟨v 0, Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
    let s : K.OrderedSimplex q := ⟨v, hinj, hmem⟩
    change orientedChainMap f G q (K.orientedTupleChain G s g) = L.orientedTupleChain G (f ∘ s) g
    rw [orientedTupleChain_coe_orderedSimplex, orientedChainMap_orientedSimplexChain]
  · rw [orientedTupleChain_of_not_injective hinj, map_zero,
      orientedTupleChain_of_not_injective fun h ↦ hinj (Function.Injective.of_comp h)]

@[simp] theorem orientedChainMap_id [DecidableEq α] (K : PreAbstractSimplicialComplex α)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    orientedChainMap (SimplicialMap.id K) G q = LinearMap.id :=
  orientedChain_ext fun s g ↦ by
    rw [orientedChainMap_orientedSimplexChain, SimplicialMap.coe_id, Function.id_comp,
      orientedTupleChain_coe_orderedSimplex, LinearMap.id_apply]

/-- Functoriality of `orientedChainMap` under composition of simplicial maps. -/
theorem orientedChainMap_comp [DecidableEq β] [DecidableEq γ]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {P : PreAbstractSimplicialComplex γ} (g : SimplicialMap L P) (f : SimplicialMap K L)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    orientedChainMap (g.comp f) G q =
      (orientedChainMap g G q).comp (orientedChainMap f G q) :=
  orientedChain_ext fun s a ↦ by
    rw [orientedChainMap_orientedSimplexChain, LinearMap.comp_apply,
      orientedChainMap_orientedSimplexChain, SimplicialMap.coe_comp, Function.comp_assoc]
    exact (orientedChainMap_orientedTupleChain_of_forall_mem g G (v := f ∘ s)
      ⟨s.faceFinset.image f, f.map_face s.faceFinset_mem,
        fun i ↦ Finset.mem_image_of_mem f (s.mem_faceFinset.mpr ⟨i, rfl⟩)⟩ a).symm

@[simp] theorem orientedChainMap_const_succ [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β)
    (v : β) (hv : ({v} : Finset β) ∈ L) (G : Type w) [AddCommGroup G] (q : ℕ) :
    orientedChainMap (SimplicialMap.const K L v hv) G (q + 1) = 0 :=
  orientedChain_ext fun s g ↦ by
    rw [orientedChainMap_orientedSimplexChain, LinearMap.zero_apply]
    exact L.orientedTupleChain_of_not_injective (fun h ↦ Fin.zero_ne_one (h rfl)) g

/-- Chain maps commute with `orientedBoundary`. -/
theorem orientedBoundary_comp_orientedChainMap [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (f : SimplicialMap K L) (G : Type w) [AddCommGroup G] (q : ℕ) :
    (L.orientedBoundary G q).comp (orientedChainMap f G (q + 1)) =
      (orientedChainMap f G q).comp (K.orientedBoundary G q) :=
  orientedChain_ext fun s g ↦ by
    simp only [LinearMap.comp_apply, orientedChainMap_orientedSimplexChain,
      orientedBoundary_orientedSimplexChain, map_sum, map_zsmul, OrderedSimplex.coe_face]
    exact L.orientedBoundary_orientedTupleChain_of_forall_mem G (v := f ∘ s)
      ⟨s.faceFinset.image f, f.map_face s.faceFinset_mem,
        fun i ↦ Finset.mem_image_of_mem f (s.mem_faceFinset.mpr ⟨i, rfl⟩)⟩ g

/-- Simplicial chain maps preserve cycles (kernels of outgoing boundaries). -/
theorem map_mem_ker_orientedOutBoundary [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (f : SimplicialMap K L) (G : Type w) [AddCommGroup G] :
    ∀ {q : ℕ} {x : K.OrientedChain G q}, x ∈ LinearMap.ker (K.orientedOutBoundary G q) →
      orientedChainMap f G q x ∈ LinearMap.ker (L.orientedOutBoundary G q)
  | 0, _, _ => LinearMap.mem_ker.mpr rfl
  | r + 1, x, hx => by
    have hx' : K.orientedBoundary G r x = 0 := LinearMap.mem_ker.mp hx
    have h := LinearMap.congr_fun (orientedBoundary_comp_orientedChainMap f G r) x
    simp only [LinearMap.comp_apply, hx', map_zero] at h
    exact LinearMap.mem_ker.mpr h

/-- Induced homomorphism `f_* : H_q(K; G) → H_q(L; G)` on oriented simplicial homology. -/
def orientedHomologyMap [DecidableEq β] {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} (f : SimplicialMap K L) (G : Type w) [AddCommGroup G]
    (q : ℕ) : K.OrientedHomology G q →ₗ[ℤ] L.OrientedHomology G q :=
  Submodule.mapQ _ _
    ((orientedChainMap f G q).restrict (p := LinearMap.ker (K.orientedOutBoundary G q))
      (q := LinearMap.ker (L.orientedOutBoundary G q)) fun _ hx ↦
        map_mem_ker_orientedOutBoundary f G hx)
    (fun ⟨_, _⟩ hxb ↦ by
      rcases LinearMap.mem_range.mp hxb with ⟨y, rfl⟩
      simp only [Submodule.mem_comap, LinearMap.mem_range, LinearMap.restrict_apply,
        Submodule.coe_subtype]
      exact ⟨orientedChainMap f G (q + 1) y,
        LinearMap.congr_fun (orientedBoundary_comp_orientedChainMap f G q) y⟩)

@[simp] theorem orientedHomologyMap_mk [DecidableEq β] {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} (f : SimplicialMap K L) (G : Type w) [AddCommGroup G]
    (q : ℕ) (z : LinearMap.ker (K.orientedOutBoundary G q)) :
    orientedHomologyMap f G q (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨orientedChainMap f G q z.val,
        map_mem_ker_orientedOutBoundary f G z.property⟩ := by rfl

@[simp] theorem orientedHomologyMap_id [DecidableEq α] (K : PreAbstractSimplicialComplex α)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    orientedHomologyMap (SimplicialMap.id K) G q = LinearMap.id := by
  apply Submodule.linearMap_qext; ext ⟨z, hz⟩; simp

/-- Functoriality of `orientedHomologyMap` under composition of simplicial maps. -/
theorem orientedHomologyMap_comp [DecidableEq β] [DecidableEq γ]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {P : PreAbstractSimplicialComplex γ} (g : SimplicialMap L P) (f : SimplicialMap K L)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    orientedHomologyMap (g.comp f) G q =
      (orientedHomologyMap g G q).comp (orientedHomologyMap f G q) := by
  apply Submodule.linearMap_qext; ext ⟨z, hz⟩; simp [orientedChainMap_comp]

@[simp] theorem orientedHomologyMap_const_succ [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β)
    (v : β) (hv : ({v} : Finset β) ∈ L) (G : Type w) [AddCommGroup G] (q : ℕ) :
    orientedHomologyMap (SimplicialMap.const K L v hv) G (q + 1) = 0 := by
  apply Submodule.linearMap_qext; ext ⟨z, hz⟩
  change orientedHomologyMap (SimplicialMap.const K L v hv) G (q + 1)
    (Submodule.Quotient.mk ⟨z, hz⟩) = 0
  rw [orientedHomologyMap_mk]; simp
end BoundaryAndHomology
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex
section HomologyBridge
variable {α : Type u} [LinearOrder α] (K : AbstractSimplicialComplex α)

/-- Compatibility of `precomplexOrientedChainEquivOrdered` with the simplicial boundary
operator. -/
theorem boundary_comp_precomplexOrientedChainEquivOrdered (q : ℕ) :
    (TauCeti.OrderedSimplicialChain.boundary ℤ q).comp
        (K.precomplexOrientedChainEquivOrdered (q + 1)).toLinearMap =
      (K.precomplexOrientedChainEquivOrdered q).toLinearMap.comp
        (K.toPreAbstractSimplicialComplex.orientedBoundary ℤ q) := by
  refine PreAbstractSimplicialComplex.orientedChain_ext fun s n ↦ ?_
  have hs_mem : Finset.univ.image s ∈ K :=
    (Finset.map_eq_image ⟨s, s.injective⟩ Finset.univ) ▸ s.faceFinset_mem
  have hn : K.toPreAbstractSimplicialComplex.orientedSimplexChain ℤ s n =
      n • K.toPreAbstractSimplicialComplex.orientedSimplexChain ℤ s 1 := by
    rw [← PreAbstractSimplicialComplex.orientedSimplexChain_zsmul, smul_eq_mul, mul_one]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hn, map_zsmul]; congr 1
  rw [← PreAbstractSimplicialComplex.orientedTupleChain_coe_orderedSimplex,
    K.precomplexOrientedChainEquivOrdered_orientedTupleChain,
    TauCeti.OrderedSimplicialChain.boundary_tupleChain hs_mem,
    PreAbstractSimplicialComplex.orientedTupleChain_coe_orderedSimplex,
    PreAbstractSimplicialComplex.orientedBoundary_orientedSimplexChain, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, ← PreAbstractSimplicialComplex.orientedTupleChain_coe_orderedSimplex,
    PreAbstractSimplicialComplex.OrderedSimplex.coe_face,
    K.precomplexOrientedChainEquivOrdered_orientedTupleChain]

/-- Canonical `ℤ`-linear isomorphism between `OrientedHomology ℤ q` and `SimplicialHomology ℤ q`
when `α` carries a linear order. -/
def orientedHomologyEquivSimplicialHomology (q : ℕ) :
    K.toPreAbstractSimplicialComplex.OrientedHomology ℤ q ≃ₗ[ℤ] K.SimplicialHomology ℤ q := by
  let e := K.precomplexOrientedChainEquivOrdered q
  have hker : ∀ x : K.toPreAbstractSimplicialComplex.OrientedChain ℤ q,
      x ∈ LinearMap.ker (K.toPreAbstractSimplicialComplex.orientedOutBoundary ℤ q) ↔
        e x ∈ LinearMap.ker (K.orderedOutBoundary ℤ q) := fun x ↦ by
    cases q with
    | zero => simp
    | succ r =>
      change K.toPreAbstractSimplicialComplex.orientedBoundary ℤ r x = 0 ↔
        TauCeti.OrderedSimplicialChain.boundary ℤ r (e x) = 0
      have hc := LinearMap.congr_fun (K.boundary_comp_precomplexOrientedChainEquivOrdered r) x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hc
      rw [show e x = K.precomplexOrientedChainEquivOrdered (r + 1) x from rfl, hc]
      exact ⟨fun h ↦ by rw [h, map_zero],
        fun h ↦ (K.precomplexOrientedChainEquivOrdered r).injective (by rw [h, map_zero])⟩
  let eKer : LinearMap.ker (K.toPreAbstractSimplicialComplex.orientedOutBoundary ℤ q) ≃ₗ[ℤ]
      LinearMap.ker (K.orderedOutBoundary ℤ q) :=
    { toFun := fun z ↦ ⟨e z.val, (hker z.val).mp z.property⟩
      invFun := fun w ↦ ⟨e.symm w.val, (hker (e.symm w.val)).mpr (by simp [e, w.property])⟩
      left_inv := fun z ↦ Subtype.ext (e.symm_apply_apply z.val)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.val)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul e _ _) }
  refine Submodule.Quotient.equiv _ _ eKer ?_
  ext ⟨w, _⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨_, _⟩, ⟨y, rfl⟩, hzw⟩
    refine ⟨K.precomplexOrientedChainEquivOrdered (q + 1) y, ?_⟩
    have hc := LinearMap.congr_fun (K.boundary_comp_precomplexOrientedChainEquivOrdered q) y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hc
    exact hc.trans (congrArg Subtype.val hzw)
  · rintro ⟨u, rfl⟩
    let y := (K.precomplexOrientedChainEquivOrdered (q + 1)).symm u
    have hc := LinearMap.congr_fun (K.boundary_comp_precomplexOrientedChainEquivOrdered q) y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, y, LinearEquiv.apply_symm_apply]
        at hc
    exact ⟨⟨K.toPreAbstractSimplicialComplex.orientedBoundary ℤ q y,
      K.toPreAbstractSimplicialComplex.orientedBoundary_le_ker_orientedOutBoundary ℤ q ⟨y, rfl⟩⟩,
      ⟨y, rfl⟩, Subtype.ext hc.symm⟩
end HomologyBridge
end AbstractSimplicialComplex

/-! ### 3. Simplicial contiguity chain homotopy and homology invariance -/

namespace PreAbstractSimplicialComplex
section ContiguityInvariance
variable {α : Type u} {β : Type v}

private def prismTuple {q : ℕ} (f₁ f₂ : α → β) (v : Fin (q + 1) → α) (p : Fin (q + 1))
    (k : Fin (q + 2)) : β :=
  if hk : (k : ℕ) ≤ (p : ℕ) then f₁ (v ⟨k, Nat.lt_of_le_of_lt hk p.isLt⟩)
  else f₂ (v ⟨(k : ℕ) - 1, by omega⟩)

private def hybridTuple {q : ℕ} (f₁ f₂ : α → β) (v : Fin (q + 1) → α) (r : Fin (q + 2))
    (i : Fin (q + 1)) : β := if (i : ℕ) < (r : ℕ) then f₁ (v i) else f₂ (v i)

private theorem prismTuple_comp_castSucc {q : ℕ} (f₁ f₂ : α → β) (v : Fin (q + 1) → α)
    (p : Fin (q + 1)) :
    prismTuple f₁ f₂ v p ∘ p.castSucc.succAbove = hybridTuple f₁ f₂ v p.castSucc := by
  ext i; dsimp only [Function.comp_apply, prismTuple, hybridTuple]
  by_cases hi : (i : ℕ) < (p : ℕ)
  · have hlt : i.castSucc < p.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hi
    rw [Fin.succAbove_of_castSucc_lt p.castSucc i hlt]
    split_ifs <;> first
      | rfl
      | (exfalso; simp only [Fin.val_castSucc] at *; omega)
  · have hge : p.castSucc ≤ i.castSucc := Fin.castSucc_le_castSucc_iff.mpr (not_lt.mp hi)
    rw [Fin.succAbove_of_le_castSucc p.castSucc i hge]
    split_ifs <;> first
      | (exfalso; simp only [Fin.val_castSucc, Fin.val_succ] at *; omega)
      | rfl

private theorem prismTuple_comp_succ {q : ℕ} (f₁ f₂ : α → β) (v : Fin (q + 1) → α)
    (p : Fin (q + 1)) :
    prismTuple f₁ f₂ v p ∘ p.succ.succAbove = hybridTuple f₁ f₂ v p.succ := by
  ext i; dsimp only [Function.comp_apply, prismTuple, hybridTuple]
  by_cases hi : (i : ℕ) ≤ (p : ℕ)
  · have hlt : i.castSucc < p.succ := Fin.lt_def.mpr (by simp; omega)
    rw [Fin.succAbove_of_castSucc_lt p.succ i hlt]
    split_ifs <;> first
      | rfl
      | (exfalso; simp only [Fin.val_castSucc, Fin.val_succ] at *; omega)
  · have hge : p.succ ≤ i.castSucc := Fin.le_def.mpr (by simp; omega)
    rw [Fin.succAbove_of_le_castSucc p.succ i hge]
    split_ifs <;> first
      | (exfalso; simp only [Fin.val_succ] at *; omega)
      | rfl

private theorem prismTuple_offdiag_lt {m : ℕ} (f₁ f₂ : α → β) (v : Fin (m + 2) → α)
    {p : Fin (m + 2)} {p' : Fin (m + 1)} (hp : (p' : ℕ) < (p : ℕ)) :
    prismTuple f₁ f₂ v p ∘ (p.castSucc.succAbove (p.succAbove p')).succAbove =
      prismTuple f₁ f₂ (v ∘ (⟨p', by omega⟩ : Fin (m + 2)).succAbove)
        ⟨(p : ℕ) - 1, by omega⟩ := by
  have hk : p.castSucc.succAbove (p.succAbove p') = ⟨p', by omega⟩ := by
    have h1 : p'.castSucc < p := Fin.lt_def.mpr (by simp; omega)
    have h2 : p'.castSucc.castSucc < p.castSucc := Fin.castSucc_lt_castSucc_iff.mpr h1
    rw [Fin.succAbove_of_castSucc_lt p p' h1,
      Fin.succAbove_of_castSucc_lt p.castSucc p'.castSucc h2]; rfl
  rw [hk]; ext i; dsimp only [Function.comp_apply, prismTuple]
  by_cases hi1 : (i : ℕ) < (p' : ℕ)
  · have hlt : i.castSucc < (⟨p', by omega⟩ : Fin (m + 3)) := Fin.lt_def.mpr (by simp; omega)
    rw [Fin.succAbove_of_castSucc_lt _ i hlt]
    split_ifs <;> first
      | (congr 1; congr 1
         exact (Fin.succAbove_of_castSucc_lt (⟨p', by omega⟩ : Fin (m + 2))
           ⟨i, by omega⟩ (Fin.lt_def.mpr (by simp; omega))).symm)
      | (exfalso; simp only [Fin.val_castSucc] at *; omega)
  · have hge : (⟨p', by omega⟩ : Fin (m + 3)) ≤ i.castSucc := Fin.le_def.mpr (by simp; omega)
    rw [Fin.succAbove_of_le_castSucc _ i hge]
    by_cases hi2 : (i : ℕ) ≤ (p : ℕ) - 1
    · split_ifs <;> first
        | (congr 1; congr 1
           exact (Fin.succAbove_of_le_castSucc (⟨p', by omega⟩ : Fin (m + 2))
             ⟨i, by omega⟩ (Fin.le_def.mpr (by simp; omega))).symm)
        | (exfalso; simp only [Fin.val_succ] at *; omega)
    · split_ifs <;> first
        | (exfalso; simp only [Fin.val_succ] at *; omega)
        | (congr 1; congr 1
           have hs := Fin.succAbove_of_le_castSucc (⟨p', by omega⟩ : Fin (m + 2))
             ⟨(i : ℕ) - 1, by omega⟩ (Fin.le_def.mpr (by simp; omega))
           rw [hs]; ext; simp; omega)

private theorem prismTuple_offdiag_ge {m : ℕ} (f₁ f₂ : α → β) (v : Fin (m + 2) → α)
    {p : Fin (m + 2)} {p' : Fin (m + 1)} (hp : ¬ (p' : ℕ) < (p : ℕ)) :
    prismTuple f₁ f₂ v p ∘ (p.castSucc.succAbove (p.succAbove p')).succAbove =
      prismTuple f₁ f₂ (v ∘ (⟨(p' : ℕ) + 1, by omega⟩ : Fin (m + 2)).succAbove)
        ⟨p, by omega⟩ := by
  have hk : p.castSucc.succAbove (p.succAbove p') = ⟨(p' : ℕ) + 2, by omega⟩ := by
    have h1 : p ≤ p'.castSucc := Fin.le_def.mpr (by simp; omega)
    have h2 : p.castSucc ≤ p'.succ.castSucc := Fin.le_def.mpr (by simp; omega)
    rw [Fin.succAbove_of_le_castSucc p p' h1,
      Fin.succAbove_of_le_castSucc p.castSucc p'.succ h2]; rfl
  rw [hk]; ext i; dsimp only [Function.comp_apply, prismTuple]
  by_cases hi1 : (i : ℕ) ≤ (p : ℕ)
  · have hlt : i.castSucc < (⟨(p' : ℕ) + 2, by omega⟩ : Fin (m + 3)) :=
      Fin.lt_def.mpr (by simp; omega)
    rw [Fin.succAbove_of_castSucc_lt _ i hlt]
    split_ifs <;> first
      | (congr 1; congr 1
         exact (Fin.succAbove_of_castSucc_lt (⟨(p' : ℕ) + 1, by omega⟩ : Fin (m + 2))
           ⟨i, by omega⟩ (Fin.lt_def.mpr (by simp; omega))).symm)
      | (exfalso; simp only [Fin.val_castSucc] at *; omega)
  · by_cases hi2 : (i : ℕ) < (p' : ℕ) + 2
    · have hlt : i.castSucc < (⟨(p' : ℕ) + 2, by omega⟩ : Fin (m + 3)) :=
        Fin.lt_def.mpr (by simp; omega)
      rw [Fin.succAbove_of_castSucc_lt _ i hlt]
      split_ifs <;> first
        | (exfalso; simp only [Fin.val_castSucc] at *; omega)
        | (congr 1; congr 1
           exact (Fin.succAbove_of_castSucc_lt (⟨(p' : ℕ) + 1, by omega⟩ : Fin (m + 2))
             ⟨(i : ℕ) - 1, by omega⟩ (Fin.lt_def.mpr (by simp; omega))).symm)
    · have hge : (⟨(p' : ℕ) + 2, by omega⟩ : Fin (m + 3)) ≤ i.castSucc :=
        Fin.le_def.mpr (by simp; omega)
      rw [Fin.succAbove_of_le_castSucc _ i hge]
      split_ifs <;> first
        | (exfalso; simp only [Fin.val_succ] at *; omega)
        | (congr 1; congr 1
           have hs := Fin.succAbove_of_le_castSucc (⟨(p' : ℕ) + 1, by omega⟩ : Fin (m + 2))
             ⟨(i : ℕ) - 1, by omega⟩ (Fin.le_def.mpr (by simp; omega))
           rw [hs]; ext; simp; omega)

private theorem fin_sum_sub_succ {M : Type*} [AddCommGroup M] :
    ∀ (n : ℕ) (F : Fin (n + 2) → M),
      (∑ p : Fin (n + 1), (F p.castSucc - F p.succ)) = F 0 - F (Fin.last (n + 1))
  | 0, F => by simp
  | n + 1, F => by
    rw [Fin.sum_univ_castSucc]
    have hrec := fin_sum_sub_succ n (F ∘ Fin.castSucc)
    simp only [Function.comp_apply, Fin.castSucc_zero] at hrec
    have heq : (∑ x : Fin (n + 1), (F x.castSucc.castSucc - F x.succ.castSucc)) =
        ∑ x : Fin (n + 1), (F x.castSucc.castSucc - F x.castSucc.succ) :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [← heq, hrec, Fin.succ_last]; abel

/-- Explicit prism chain homotopy between `orientedChainMap f₁` and `orientedChainMap f₂` for
contiguous simplicial maps `f₁, f₂ : K → L`. -/
theorem AreContiguous.exists_chainHomotopy [DecidableEq β] {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} {f₁ f₂ : SimplicialMap K L} (hfg : AreContiguous f₁ f₂)
    (G : Type w) [AddCommGroup G] :
    ∃ P : (q : ℕ) → K.OrientedChain G q →ₗ[ℤ] L.OrientedChain G (q + 1),
      (L.orientedBoundary G 0).comp (P 0) =
        orientedChainMap f₂ G 0 - orientedChainMap f₁ G 0 ∧
      ∀ m : ℕ,
        (L.orientedBoundary G (m + 1)).comp (P (m + 1)) + (P m).comp (K.orientedBoundary G m) =
          orientedChainMap f₂ G (m + 1) - orientedChainMap f₁ G (m + 1) := by
  let _ : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  let Pcell (q : ℕ) : (K.FaceCell q →₀ G) →ₗ[ℤ] L.OrientedChain G (q + 1) :=
    Finsupp.lsum ℤ fun c : K.FaceCell q ↦
      { toFun := fun g ↦ ∑ p : Fin (q + 1), (-1 : ℤ) ^ (p : ℕ) •
          L.orientedTupleChain G (prismTuple f₁ f₂ (c.val.val.orderEmbOfFin c.property) p) g
        map_add' := fun a b ↦ by
          simp only [orientedTupleChain_add, smul_add, Finset.sum_add_distrib]
        map_smul' := fun n g ↦ by
          simp only [RingHom.id_apply, orientedTupleChain_zsmul, Finset.smul_sum,
            smul_comm ((-1 : ℤ) ^ _) n] }
  let P (q : ℕ) : K.OrientedChain G q →ₗ[ℤ] L.OrientedChain G (q + 1) :=
    (Pcell q).comp (K.orientedChainEquivFaceCell G q).toLinearMap
  have hPsingle : ∀ (q : ℕ) (c : K.FaceCell q) (g : G),
      P q ((K.orientedChainEquivFaceCell G q).symm (Finsupp.single c g)) =
        Pcell q (Finsupp.single c g) := fun q c g ↦ by
    simp only [P, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  have hmem_prism : ∀ {q : ℕ} (c : K.FaceCell q) (p : Fin (q + 1)),
      ∃ τ ∈ L, ∀ k, prismTuple f₁ f₂ (c.val.val.orderEmbOfFin c.property) p k ∈ τ := fun c p ↦
    ⟨c.val.val.image f₁ ∪ c.val.val.image f₂, hfg c.val.property, fun k ↦ by
      dsimp only [prismTuple]; split_ifs
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ _ _))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ _ _))⟩
  refine ⟨P, LinearMap.ext fun x ↦ ?_, fun m ↦ LinearMap.ext fun x ↦ ?_⟩
  · rw [← (K.orientedChainEquivFaceCell G 0).symm_apply_apply x]
    generalize K.orientedChainEquivFaceCell G 0 x = y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | single c g =>
      simp only [LinearMap.comp_apply, LinearMap.sub_apply]
      rw [hPsingle 0 c g, orientedChainEquivFaceCell_symm_single]
      have hp0 : Pcell 0 (Finsupp.single c g) =
          L.orientedTupleChain G (prismTuple f₁ f₂ (c.val.val.orderEmbOfFin c.property) 0) g := by
        simp only [Pcell, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk]
        exact (Fin.sum_univ_one _).trans (by simp)
      have hc0 : ((0 : Fin 1).castSucc).succAbove = (0 : Fin 2).succAbove := rfl
      have hs0 : ((0 : Fin 1).succ).succAbove = (1 : Fin 2).succAbove := rfl
      rw [hp0, L.orientedBoundary_orientedTupleChain_of_forall_mem G (hmem_prism c 0) g,
        Fin.sum_univ_two, ← hc0, ← hs0, prismTuple_comp_castSucc (p := (0 : Fin 1)),
        prismTuple_comp_succ (p := (0 : Fin 1)),
        orientedChainMap_orientedTupleChain_of_forall_mem f₂ G
          ⟨c.val.val, c.val.property, fun i ↦ Finset.orderEmbOfFin_mem _ _ i⟩,
        orientedChainMap_orientedTupleChain_of_forall_mem f₁ G
          ⟨c.val.val, c.val.property, fun i ↦ Finset.orderEmbOfFin_mem _ _ i⟩]
      have h0 : hybridTuple f₁ f₂ (c.val.val.orderEmbOfFin c.property) 0 =
          f₂ ∘ c.val.val.orderEmbOfFin c.property := by
        ext i; simp [hybridTuple]
      have h1 : hybridTuple f₁ f₂ (c.val.val.orderEmbOfFin c.property) 1 =
          f₁ ∘ c.val.val.orderEmbOfFin c.property := by
        ext i; fin_cases i; simp [hybridTuple]
      simp [h0, h1, sub_eq_add_neg]
  · rw [← (K.orientedChainEquivFaceCell G (m + 1)).symm_apply_apply x]
    generalize K.orientedChainEquivFaceCell G (m + 1) x = y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | single c g =>
      let v : Fin (m + 2) → α := c.val.val.orderEmbOfFin c.property
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply]
      rw [hPsingle (m + 1) c g, orientedChainEquivFaceCell_symm_single]
      have hface : ∀ j : Fin (m + 2), ∃ cj : K.FaceCell m,
          v ∘ j.succAbove = cj.val.val.orderEmbOfFin cj.property ∧
            P m (K.orientedTupleChain G (v ∘ j.succAbove) g) = Pcell m (Finsupp.single cj g) :=
        fun j ↦ by
          let σj := c.val.val.erase (v j)
          have hcardj : σj.card = m + 1 := by
            rw [Finset.card_erase_of_mem
                (Finset.orderEmbOfFin_mem c.val.val c.property j), c.property]; omega
          let cj : K.FaceCell m :=
              ⟨⟨σj, (K.isRelLowerSet_faces c.val.property).2 (Finset.erase_subset _ _)
            (Finset.card_pos.mp (by omega))⟩, hcardj⟩
          have hemb : v ∘ j.succAbove = cj.val.val.orderEmbOfFin cj.property :=
            Finset.orderEmbOfFin_unique cj.property (fun i ↦ Finset.mem_erase.mpr
              ⟨fun h ↦ j.succAbove_ne i ((c.val.val.orderEmbOfFin c.property).injective h),
                Finset.orderEmbOfFin_mem _ _ _⟩)
              ((c.val.val.orderEmbOfFin c.property).strictMono.comp (Fin.strictMono_succAbove j))
          exact ⟨cj, hemb, by
            rw [hemb, ← K.orientedChainEquivFaceCell_symm_single G cj g, hPsingle m cj g]⟩
      let H (p : Fin (m + 2)) (k : Fin (m + 3)) := (-1 : ℤ) ^ ((p : ℕ) + (k : ℕ)) •
        L.orientedTupleChain G (prismTuple f₁ f₂ v p ∘ k.succAbove) g
      have hLHS1 : L.orientedBoundary G (m + 1) (Pcell (m + 1) (Finsupp.single c g)) =
          ∑ p : Fin (m + 2), ∑ k : Fin (m + 3), H p k := by
        simp only [Pcell, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_zsmul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [L.orientedBoundary_orientedTupleChain_of_forall_mem G (hmem_prism c p) g,
          Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, ← pow_add]
      have hLHS2 : P m (K.orientedBoundary G m (K.orientedTupleChain G v g)) =
          ∑ j : Fin (m + 2), ∑ p' : Fin (m + 1), (-1 : ℤ) ^ ((j : ℕ) + (p' : ℕ)) •
            L.orientedTupleChain G (prismTuple f₁ f₂ (v ∘ j.succAbove) p') g := by
        rw [K.orientedBoundary_orientedTupleChain_of_forall_mem G
          ⟨c.val.val, c.val.property, fun i ↦ Finset.orderEmbOfFin_mem _ _ i⟩ g, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        obtain ⟨cj, hemb, hcj⟩ := hface j
        rw [map_zsmul, hcj]
        simp only [Pcell, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum]
        exact Finset.sum_congr rfl fun p' _ ↦ by rw [smul_smul, ← pow_add, ← hemb]
      change L.orientedBoundary G (m + 1) (Pcell (m + 1) (Finsupp.single c g)) +
        P m (K.orientedBoundary G m (K.orientedTupleChain G v g)) = _
      rw [hLHS1, hLHS2]
      have hsplit : ∀ p : Fin (m + 2), (∑ k : Fin (m + 3), H p k) =
          (L.orientedTupleChain G (hybridTuple f₁ f₂ v p.castSucc) g -
            L.orientedTupleChain G (hybridTuple f₁ f₂ v p.succ) g) +
            ∑ p' : Fin (m + 1), H p (p.castSucc.succAbove (p.succAbove p')) := fun p ↦ by
        rw [Fin.sum_univ_succAbove (H p) p.castSucc,
          Fin.sum_univ_succAbove (fun j ↦ H p (p.castSucc.succAbove j)) p]
        have hd1 : H p p.castSucc = L.orientedTupleChain G (hybridTuple f₁ f₂ v p.castSucc) g := by
          simp only [H, Fin.val_castSucc, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul,
            prismTuple_comp_castSucc]
        have hps : p.castSucc.succAbove p = p.succ :=
          Fin.succAbove_of_le_castSucc p.castSucc p le_rfl
        have hpow : (-1 : ℤ) ^ ((p : ℕ) + (p.succ : ℕ)) = -1 := by
          rw [Fin.val_succ, ← add_assoc, ← two_mul, pow_add, pow_mul, neg_one_sq, one_pow, pow_one,
            one_mul]
        have hd2 : H p (p.castSucc.succAbove p) =
            -L.orientedTupleChain G (hybridTuple f₁ f₂ v p.succ) g := by
          rw [hps]; dsimp only [H]; rw [hpow, neg_one_smul, prismTuple_comp_succ]
        rw [hd1, hd2, sub_eq_add_neg, add_assoc]
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [fin_sum_sub_succ (m + 1) (fun r ↦ L.orientedTupleChain G (hybridTuple f₁ f₂ v r) g),
        add_assoc]
      have hcancel : (∑ x : Fin (m + 2), ∑ p' : Fin (m + 1),
            H x (x.castSucc.succAbove (x.succAbove p'))) +
          (∑ j : Fin (m + 2), ∑ p' : Fin (m + 1), (-1 : ℤ) ^ ((j : ℕ) + (p' : ℕ)) •
            L.orientedTupleChain G (prismTuple f₁ f₂ (v ∘ j.succAbove) p') g) = 0 := by
        rw [← Finset.sum_product', ← Finset.sum_product', ← eq_neg_iff_add_eq_zero,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_bij
          (fun x _ ↦ if h : (x.2 : ℕ) < (x.1 : ℕ) then
              (⟨x.2, by omega⟩, ⟨(x.1 : ℕ) - 1, by omega⟩)
            else (⟨(x.2 : ℕ) + 1, by omega⟩, ⟨x.1, by omega⟩))
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · rintro ⟨p₁, p₁'⟩ _ ⟨p₂, p₂'⟩ _ heq
          dsimp only at heq
          split_ifs at heq with h1 h2
          · simp only [Prod.mk.injEq, Fin.ext_iff] at heq; ext <;> simp <;> omega
          · simp only [Prod.mk.injEq, Fin.ext_iff] at heq; omega
          · simp only [Prod.mk.injEq, Fin.ext_iff] at heq; omega
          · simp only [Prod.mk.injEq, Fin.ext_iff] at heq; ext <;> simp <;> omega
        · rintro ⟨j, q'⟩ _
          by_cases hjq : (j : ℕ) ≤ (q' : ℕ)
          · refine ⟨(⟨(q' : ℕ) + 1, by omega⟩, ⟨j, by omega⟩), Finset.mem_univ _, ?_⟩
            dsimp only
            split_ifs with h
            · ext <;> simp
            · exfalso; omega
          · refine ⟨(⟨q', by omega⟩, ⟨(j : ℕ) - 1, by omega⟩), Finset.mem_univ _, ?_⟩
            dsimp only
            split_ifs with h
            · exfalso; omega
            · ext <;> simp; omega
        · rintro ⟨p, p'⟩ _; dsimp only [H]; split_ifs with hp
          · have hk : (p.castSucc.succAbove (p.succAbove p') : ℕ) = p' := by
              have h1 : p'.castSucc < p := Fin.lt_def.mpr (by simp; omega)
              have h2 : p'.castSucc.castSucc < p.castSucc := Fin.castSucc_lt_castSucc_iff.mpr h1
              rw [Fin.succAbove_of_castSucc_lt p p' h1,
                Fin.succAbove_of_castSucc_lt p.castSucc p'.castSucc h2]; rfl
            have hsign : (-1 : ℤ) ^ ((p : ℕ) + (p.castSucc.succAbove (p.succAbove p') : ℕ)) =
                -((-1 : ℤ) ^ ((p' : ℕ) + ((p : ℕ) - 1))) := by
              rw [hk, show (p : ℕ) + p' = (p' + (p - 1)) + 1 by omega, pow_add, pow_one,
                mul_neg_one]
            rw [hsign, prismTuple_offdiag_lt f₁ f₂ v hp, neg_smul]
          · have hk : (p.castSucc.succAbove (p.succAbove p') : ℕ) = (p' : ℕ) + 2 := by
              have h1 : p ≤ p'.castSucc := Fin.le_def.mpr (by simp; omega)
              have h2 : p.castSucc ≤ p'.succ.castSucc := Fin.le_def.mpr (by simp; omega)
              rw [Fin.succAbove_of_le_castSucc p p' h1,
                Fin.succAbove_of_le_castSucc p.castSucc p'.succ h2]; rfl
            have hsign : (-1 : ℤ) ^ ((p : ℕ) + (p.castSucc.succAbove (p.succAbove p') : ℕ)) =
                -((-1 : ℤ) ^ (((p' : ℕ) + 1) + (p : ℕ))) := by
              rw [hk, show (p : ℕ) + (p' + 2) = ((p' + 1) + p) + 1 by omega, pow_add, pow_one,
                mul_neg_one]
            rw [hsign, prismTuple_offdiag_ge f₁ f₂ v hp, neg_smul]
      rw [hcancel, add_zero,
        orientedChainMap_orientedTupleChain_of_forall_mem f₂ G
          ⟨c.val.val, c.val.property, fun i ↦ Finset.orderEmbOfFin_mem _ _ i⟩,
        orientedChainMap_orientedTupleChain_of_forall_mem f₁ G
          ⟨c.val.val, c.val.property, fun i ↦ Finset.orderEmbOfFin_mem _ _ i⟩]
      have h0 : hybridTuple f₁ f₂ v 0 = f₂ ∘ v := by ext i; simp [hybridTuple]
      have hlast : hybridTuple f₁ f₂ v (Fin.last (m + 2)) = f₁ ∘ v := by
        ext i; simp [hybridTuple, i.isLt]
      rw [h0, hlast]

/-- Contiguous simplicial maps induce identical homomorphisms on `OrientedHomology`. -/
theorem AreContiguous.orientedHomologyMap_eq [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {f₁ f₂ : SimplicialMap K L} (hfg : AreContiguous f₁ f₂) (G : Type w) [AddCommGroup G]
    (q : ℕ) : orientedHomologyMap f₁ G q = orientedHomologyMap f₂ G q := by
  obtain ⟨P, hP0, hP⟩ := hfg.exists_chainHomotopy G
  apply Submodule.linearMap_qext; ext ⟨z, hz⟩
  change orientedHomologyMap f₁ G q (Submodule.Quotient.mk ⟨z, hz⟩) =
    orientedHomologyMap f₂ G q (Submodule.Quotient.mk ⟨z, hz⟩)
  rw [orientedHomologyMap_mk, orientedHomologyMap_mk, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, LinearMap.mem_range]
  refine ⟨-P q z, ?_⟩
  cases q with
  | zero =>
    have h := LinearMap.congr_fun hP0 z; simp only [LinearMap.comp_apply, LinearMap.sub_apply] at h
    change L.orientedBoundary G 0 (-P 0 z) = orientedChainMap f₁ G 0 z - orientedChainMap f₂ G 0 z
    rw [map_neg, h, neg_sub]
  | succ m =>
    have hz' : K.orientedBoundary G m z = 0 := LinearMap.mem_ker.mp hz
    have h := LinearMap.congr_fun (hP m) z
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, hz', map_zero,
      add_zero] at h
    change L.orientedBoundary G (m + 1) (-P (m + 1) z) =
      orientedChainMap f₁ G (m + 1) z - orientedChainMap f₂ G (m + 1) z
    rw [map_neg, h, neg_sub]

/-- Maps in the same contiguity class induce identical homomorphisms on `OrientedHomology`. -/
theorem SameContiguityClass.orientedHomologyMap_eq [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {f₁ f₂ : SimplicialMap K L} (hfg : SameContiguityClass f₁ f₂) (G : Type w) [AddCommGroup G]
    (q : ℕ) : orientedHomologyMap f₁ G q = orientedHomologyMap f₂ G q := by
  induction hfg with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (hbc.orientedHomologyMap_eq G q)

/-- Positive-degree oriented homology of any cone vanishes. -/
theorem IsCone.subsingleton_orientedHomology_succ [DecidableEq α]
    {K : PreAbstractSimplicialComplex α} {v : α} (hK : K.IsCone v) (G : Type w) [AddCommGroup G]
    (q : ℕ) : Subsingleton (K.OrientedHomology G (q + 1)) := by
  refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_
  have hc := (AreContiguous.of_isCone hK (SimplicialMap.id K)).orientedHomologyMap_eq G (q + 1)
  rw [orientedHomologyMap_id, orientedHomologyMap_const_succ] at hc
  exact LinearMap.congr_fun hc x

end ContiguityInvariance

/-! ### 4. Concrete `Fin 3` homology benchmark witnesses -/

section FinThreeWitnesses

/-- The empty precomplex `⊥` on `Fin 3` has trivial oriented homology in every degree. -/
theorem subsingleton_orientedHomology_bot_fin_three (G : Type w) [AddCommGroup G] (q : ℕ) :
    Subsingleton ((⊥ : PreAbstractSimplicialComplex (Fin 3)).OrientedHomology G q) := by
  have _ : IsEmpty ((⊥ : PreAbstractSimplicialComplex (Fin 3)).OrderedSimplex q) :=
    ⟨fun s ↦ s.faceFinset_mem⟩
  have _ : Subsingleton ((⊥ : PreAbstractSimplicialComplex (Fin 3)).OrientedChain G q) :=
    (Submodule.mkQ_surjective _).subsingleton
  exact (Submodule.mkQ_surjective _).subsingleton

/-- The filled triangle `⊤` on `Fin 3` has trivial positive-degree oriented homology. -/
theorem subsingleton_orientedHomology_top_fin_three_succ (G : Type w) [AddCommGroup G] (q : ℕ) :
    Subsingleton
      ((⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex.OrientedHomology
        G (q + 1)) := by
  have hcone : (⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex.IsCone 0 :=
    ⟨by simp [TauCeti.AbstractSimplicialComplex.mem_top_iff],
      fun _ _ ↦ TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.insert_nonempty _ _)⟩
  exact hcone.subsingleton_orientedHomology_succ G q

/-- The hollow triangle `AbstractSimplicialComplex.standardSuccSimplexBoundary 1` on `Fin 3` has
nontrivial `H_1(-; ℤ)`. -/
theorem nontrivial_orientedHomology_hollowTriangle_fin_three_one :
    Nontrivial
      ((AbstractSimplicialComplex.standardSuccSimplexBoundary 1).toPreAbstractSimplicialComplex
        |>.OrientedHomology ℤ 1) := by
  let S := AbstractSimplicialComplex.standardSuccSimplexBoundary 1
  let K := S.toPreAbstractSimplicialComplex
  have hmem : ∀ {a b : Fin 3}, a ≠ b → ({a, b} : Finset (Fin 3)) ∈ K := by
    intro a b hab
    change ({a, b} : Finset (Fin 3)) ∈ S
    rw [AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff]
    refine ⟨by simp, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ ?_⟩⟩
    have hc := congrArg Finset.card h; rw [Finset.card_pair hab, Finset.card_fin] at hc; omega
  have hmap : ∀ {a b : Fin 3}, a ≠ b → Finset.univ.image ![a, b] ∈ K := by
    intro a b hab
    have hi : Finset.univ.image ![a, b] = {a, b} := by ext x; simp [Fin.exists_fin_two, eq_comm]
    exact hi ▸ hmem hab
  let z : K.OrientedChain ℤ 1 := K.orientedTupleChain ℤ ![0, 1] 1 +
    K.orientedTupleChain ℤ ![1, 2] 1 - K.orientedTupleChain ℤ ![0, 2] 1
  have hz : z ∈ LinearMap.ker (K.orientedOutBoundary ℤ 1) := by
    change K.orientedBoundary ℤ 0 z = 0
    dsimp only [z]; rw [map_sub, map_add,
      K.orientedBoundary_orientedTupleChain ℤ (hmap (by decide)),
      K.orientedBoundary_orientedTupleChain ℤ (hmap (by decide)),
      K.orientedBoundary_orientedTupleChain ℤ (hmap (by decide)),
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h1 : (![(0 : Fin 3), 1] ∘ (0 : Fin 2).succAbove) = ![1] := by ext k; fin_cases k; rfl
    have h2 : (![(0 : Fin 3), 1] ∘ (1 : Fin 2).succAbove) = ![0] := by ext k; fin_cases k; rfl
    have h3 : (![(1 : Fin 3), 2] ∘ (0 : Fin 2).succAbove) = ![2] := by ext k; fin_cases k; rfl
    have h4 : (![(1 : Fin 3), 2] ∘ (1 : Fin 2).succAbove) = ![1] := by ext k; fin_cases k; rfl
    have h5 : (![(0 : Fin 3), 2] ∘ (0 : Fin 2).succAbove) = ![2] := by ext k; fin_cases k; rfl
    have h6 : (![(0 : Fin 3), 2] ∘ (1 : Fin 2).succAbove) = ![0] := by ext k; fin_cases k; rfl
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
      h1, h2, h3, h4, h5, h6]; abel
  refine ⟨Submodule.Quotient.mk ⟨z, hz⟩, 0, fun h0 ↦ ?_⟩
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, LinearMap.mem_range] at h0
  rcases h0 with ⟨y, hy⟩
  have _ : IsEmpty (K.OrderedSimplex 2) := ⟨fun s ↦ by
    have hlt := Finset.card_lt_card
      (AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff.mp s.faceFinset_mem).2
    rw [s.card_faceFinset, Finset.card_fin] at hlt; omega⟩
  have _ : Subsingleton (K.OrientedChain ℤ 2) := (Submodule.mkQ_surjective _).subsingleton
  have hy0 : y = 0 := Subsingleton.elim y 0
  rw [hy0, map_zero] at hy
  have hz0 : z = 0 := hy.symm
  have hez := congrArg (S.precomplexOrientedChainEquivOrdered 1) hz0
  rw [map_zero] at hez
  let c01 : S.RealizationCell 1 := ⟨⟨{0, 1}, hmem (by decide)⟩, Finset.card_pair (by decide)⟩
  let c12 : S.RealizationCell 1 := ⟨⟨{1, 2}, hmem (by decide)⟩, Finset.card_pair (by decide)⟩
  let c02 : S.RealizationCell 1 := ⟨⟨{0, 2}, hmem (by decide)⟩, Finset.card_pair (by decide)⟩
  have h01 : S.precomplexOrientedChainEquivOrdered 1 z c01 = 1 := by
    dsimp only [z]
    rw [map_sub, map_add, S.precomplexOrientedChainEquivOrdered_orientedTupleChain,
      S.precomplexOrientedChainEquivOrdered_orientedTupleChain,
      S.precomplexOrientedChainEquivOrdered_orientedTupleChain, sub_apply,
      add_apply]
    have htc : ∀ (a b : Fin 3) (hab : a < b) (h : ({a, b} : Finset (Fin 3)) ∈ S),
        TauCeti.OrderedSimplicialChain.tupleChain (K := S) ℤ ![a, b] =
          Finsupp.single ⟨⟨{a, b}, h⟩, Finset.card_pair hab.ne⟩ 1 := by
      intro a b hab h
      let c : S.RealizationCell 1 := ⟨⟨{a, b}, h⟩, Finset.card_pair hab.ne⟩
      have hstrict : StrictMono ![a, b] := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
        fin_cases i; exact hab
      have hmem_c : ∀ i, ![a, b] i ∈ c.val.val := fun i ↦ by fin_cases i <;> simp [c]
      have hsort : ![a, b] = c.val.val.orderEmbOfFin c.property :=
        Finset.orderEmbOfFin_unique c.property hmem_c hstrict
      have hvemb : (c.vertexEmbedding : Fin 2 → Fin 3) = c.val.val.orderEmbOfFin c.property :=
        Finset.orderEmbOfFin_unique c.property c.vertexEmbedding_mem c.strictMono_vertexEmbedding
      rw [hsort.trans hvemb.symm, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding]
    rw [htc 0 1 (by decide) (hmem (by decide)), htc 1 2 (by decide) (hmem (by decide)),
      htc 0 2 (by decide) (hmem (by decide))]
    have hne1 : c12 ≠ c01 := by
      intro h
      have hset : c12.val.val = c01.val.val := congrArg (fun d : S.RealizationCell 1 ↦ d.val.val) h
      have h2 : (2 : Fin 3) ∈ c01.val.val :=
        hset ▸ (by decide : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))
      exact (by decide : ¬ (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) h2
    have hne2 : c02 ≠ c01 := by
      intro h
      have hset : c02.val.val = c01.val.val := congrArg (fun d : S.RealizationCell 1 ↦ d.val.val) h
      have h2 : (2 : Fin 3) ∈ c01.val.val :=
        hset ▸ (by decide : (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)))
      exact (by decide : ¬ (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) h2
    change Finsupp.single c01 (1 : ℤ) c01 + Finsupp.single c12 1 c01 -
      Finsupp.single c02 1 c01 = 1
    simp [hne1, hne2]
  rw [hez, zero_apply] at h01; exact zero_ne_one h01

end FinThreeWitnesses
end PreAbstractSimplicialComplex
