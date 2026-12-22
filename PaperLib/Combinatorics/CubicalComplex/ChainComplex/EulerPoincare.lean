module

public import PaperLib.Combinatorics.CubicalComplex.ChainComplex.Basic

import PaperLib.Combinatorics.CubicalComplex.ChainComplex.Acyclicity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Cubical Euler–Poincaré Formula and Hollow-Square Homology Witnesses

The cubical Euler–Poincaré formula `χ(K) = ∑ (-1)^n β_n(K; D)` over arbitrary division rings `D`
(both bounded-sum and `finsum` forms), together with explicit hollow-square (`∂□(⊤)`) versus
solid-square (`□(⊤)`) homology isomorphisms and Betti-number witnesses on `Fin 2`.

## Main declarations

- `CubicalComplex.bettiNumber_eq_zero_of_bound`, `CubicalComplex.eulerChar_eq_sum_bettiNumber`,
  `CubicalComplex.eulerChar_eq_finsum_bettiNumber_of_bound`,
  `CubicalComplex.eulerChar_eq_finsum_bettiNumber`: vanishing of Betti numbers above dimension
  bounds and bounded / `finsum` cubical Euler–Poincaré formulas over arbitrary division rings.
- `CubicalComplex.hollowSquareVertex`, `CubicalComplex.hollowSquareEdge`,
  `CubicalComplex.hollowSquareCycle`, `CubicalComplex.hollowSquareKerOneEquiv`,
  `CubicalComplex.hollowSquareHomologyOneEquiv`,
  `CubicalComplex.range_cubicalBoundary_zero_hollowSquare`,
  `CubicalComplex.hollowSquareHomologyZeroEquiv`: explicit `R`-linear homology isomorphisms
  `H_1(∂□(⊤); R) ≃ₗ[R] R` and `H_0(∂□(⊤); R) ≃ₗ[R] R` over arbitrary unital rings `R`.
- `CubicalComplex.bettiNumber_hollowSquare_zero`, `CubicalComplex.bettiNumber_hollowSquare_one`,
  `CubicalComplex.bettiNumber_solidSquare_one`, `CubicalComplex.exists_bettiNumber_one_pos_fin_two`,
  `CubicalComplex.exists_bettiNumber_one_eq_zero_fin_two`: hollow-square versus solid-square
  Betti-number computations and separating non-vacuity witnesses on `Fin 2`.

## References

* S. C. Divi, C. V. Verhoosel, F. Auricchio, A. Reali, E. H. van Brummelen, *Topology-preserving
  Scan-based Immersed Isogeometric Analysis*, arXiv:2106.12347 (2021) (source licensed under CC
  BY 4.0).
-/

@[expose] public section
universe u v

namespace CubicalComplex

section EulerPoincare
private theorem isEmpty_dimCell_of_bound {ι : Type u} {K : CubicalComplex ι} {d n : ℕ}
    (hd : ∀ c ∈ K, c.dim ≤ d) (hn : d < n) : IsEmpty (K.DimCell n) :=
  ⟨fun c ↦ by have := hd c.subcube c.mem; have := c.dim_eq; omega⟩

variable {ι : Type u} [LinearOrder ι]
/-- If every cell of `K` has dimension at most `d`, then `β_n(K; D) = 0` for all `d < n`. -/
theorem bettiNumber_eq_zero_of_bound {K : CubicalComplex ι} (D : Type v) [DivisionRing D]
    {d n : ℕ} (hd : ∀ c ∈ K, c.dim ≤ d) (hn : d < n) : K.bettiNumber D n = 0 := by
  have : IsEmpty (K.DimCell n) := isEmpty_dimCell_of_bound hd hn
  have : Subsingleton (K.CubicalChain D n) := inferInstance
  have : Subsingleton (K.CubicalHomology D n) := inferInstance
  rw [bettiNumber_def]; exact Module.finrank_zero_of_subsingleton

private theorem faceCount_eq_bettiNumber_add_finrank_ranges {K : CubicalComplex ι}
    (hK : K.cells.Finite) (D : Type v) [DivisionRing D] (n : ℕ) :
    K.faceCount n = K.bettiNumber D n +
      Module.finrank D (LinearMap.range (K.cubicalBoundary D n)) +
      Module.finrank D (LinearMap.range (K.cubicalOutBoundary D n)) := by
  have : Finite (K.DimCell n) := finite_dimCell_of_finite_cells hK n
  have h1 := LinearMap.finrank_range_add_finrank_ker (K.cubicalOutBoundary D n)
  let Bsub := (LinearMap.range (K.cubicalBoundary D n)).comap
    (LinearMap.ker (K.cubicalOutBoundary D n)).subtype
  have h2 := Submodule.finrank_quotient_add_finrank Bsub
  let eB : Bsub ≃ₗ[D] LinearMap.range (K.cubicalBoundary D n) :=
    (Submodule.equivMapOfInjective _ (Submodule.subtype_injective _) Bsub).trans
      (LinearEquiv.ofEq _ _ (by
        rw [Submodule.map_comap_subtype,
          inf_eq_right.mpr (K.cubicalBoundary_le_ker_cubicalOutBoundary D n)]))
  have hquot : Module.finrank D (LinearMap.ker (K.cubicalOutBoundary D n) ⧸ Bsub) =
      K.bettiNumber D n := (K.bettiNumber_def D n).symm
  rw [← finrank_cubicalChain hK D n, ← h1, ← h2, hquot, eB.finrank_eq]; omega

private theorem alternating_sum_telescope (r : ℕ → ℤ) :
    ∀ k : ℕ, ∑ n ∈ Finset.range k, (-1 : ℤ) ^ n * (r (n + 1) + r n) = r 0 - (-1 : ℤ) ^ k * r k
  | 0 => by simp
  | m + 1 => by rw [Finset.sum_range_succ, alternating_sum_telescope r m, pow_succ]; ring

/-- Cubical Euler–Poincaré formula (bounded sum): for a finite cubical complex `K` of dimension
bounded by `d` and any division ring `D`, `χ(K) = ∑_{n = 0}^d (-1)^n β_n(K; D)`. -/
theorem eulerChar_eq_sum_bettiNumber {K : CubicalComplex ι} (hK : K.cells.Finite)
    (D : Type v) [DivisionRing D] {d : ℕ} (hd : ∀ c ∈ K, c.dim ≤ d) :
    K.eulerChar = ∑ n ∈ Finset.range (d + 1), (-1 : ℤ) ^ n * (K.bettiNumber D n : ℤ) := by
  rw [K.eulerChar_eq_sum_faceCount hK hd]
  let r : ℕ → ℤ := fun n ↦ (Module.finrank D (LinearMap.range (K.cubicalOutBoundary D n)) : ℤ)
  have hr0 : r 0 = 0 := by
    dsimp only [r]; rw [cubicalOutBoundary_zero, LinearMap.range_zero, finrank_bot, Nat.cast_zero]
  have hrd1 : r (d + 1) = 0 := by
    have : IsEmpty (K.DimCell (d + 1)) := isEmpty_dimCell_of_bound hd (Nat.lt_succ_self d)
    have : Subsingleton (K.CubicalChain D (d + 1)) := inferInstance
    have : Subsingleton (LinearMap.range (K.cubicalOutBoundary D (d + 1))) :=
      ⟨fun ⟨_, x, hx⟩ ⟨_, y, hy⟩ ↦ Subtype.ext
        (hx.symm.trans ((congrArg _ (Subsingleton.elim x y)).trans hy))⟩
    dsimp only [r]; rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  have hstep (n : ℕ) : (K.faceCount n : ℤ) = (K.bettiNumber D n : ℤ) + r (n + 1) + r n := by
    have hf := faceCount_eq_bettiNumber_add_finrank_ranges hK D n; dsimp only [r]
    change (K.faceCount n : ℤ) = (K.bettiNumber D n : ℤ) +
      (Module.finrank D (LinearMap.range (K.cubicalBoundary D n)) : ℤ) + _
    rw [hf]; push_cast; ring
  calc
    ∑ n ∈ Finset.range (d + 1), (-1 : ℤ) ^ n * (K.faceCount n : ℤ)
        = ∑ n ∈ Finset.range (d + 1),
            ((-1 : ℤ) ^ n * (K.bettiNumber D n : ℤ) + (-1 : ℤ) ^ n * (r (n + 1) + r n)) :=
      Finset.sum_congr rfl fun n _ ↦ by rw [hstep n]; ring
    _ = (∑ n ∈ Finset.range (d + 1), (-1 : ℤ) ^ n * (K.bettiNumber D n : ℤ)) +
          ∑ n ∈ Finset.range (d + 1), (-1 : ℤ) ^ n * (r (n + 1) + r n) := Finset.sum_add_distrib
    _ = ∑ n ∈ Finset.range (d + 1), (-1 : ℤ) ^ n * (K.bettiNumber D n : ℤ) := by
      rw [alternating_sum_telescope r (d + 1), hr0, hrd1, mul_zero, sub_self, add_zero]

/-- Cubical Euler–Poincaré formula (`finsum` form with dimension bound `d`). -/
theorem eulerChar_eq_finsum_bettiNumber_of_bound {K : CubicalComplex ι} (hK : K.cells.Finite)
    (D : Type v) [DivisionRing D] {d : ℕ} (hd : ∀ c ∈ K, c.dim ≤ d) :
    K.eulerChar = ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (K.bettiNumber D n : ℤ) := by
  rw [K.eulerChar_eq_sum_bettiNumber hK D hd,
    finsum_eq_sum_of_support_subset _ (s := Finset.range (d + 1))]
  intro n hn; rw [Function.mem_support] at hn; rw [Finset.mem_coe, Finset.mem_range]
  by_contra hnd
  exact hn (by rw [K.bettiNumber_eq_zero_of_bound D hd (by omega), Nat.cast_zero, mul_zero])

/-- Cubical Euler–Poincaré formula (`finsum` form): for any finite cubical complex `K` and any
division ring `D`, `χ(K) = ∑ᶠ n : ℕ, (-1)^n β_n(K; D)`. -/
theorem eulerChar_eq_finsum_bettiNumber {K : CubicalComplex ι} (hK : K.cells.Finite)
    (D : Type v) [DivisionRing D] :
    K.eulerChar = ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (K.bettiNumber D n : ℤ) :=
  eulerChar_eq_finsum_bettiNumber_of_bound hK D (d := hK.toFinset.sup Subcube.dim)
    (fun _ hc ↦ Finset.le_sup (f := Subcube.dim) (hK.mem_toFinset.mpr hc))
end EulerPoincare

section HollowSquareWitnesses
/-- The `(b₀, b₁)`-corner `0`-cell of the hollow square `∂□(⊤)` on `Fin 2`. -/
def hollowSquareVertex (b₀ b₁ : Bool) :
    (cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).DimCell 0 :=
  ⟨Subcube.vertex ![b₀, b₁], mem_cubeBoundary_iff.mpr (lt_of_le_of_ne le_top fun h ↦ by
    have h0 := congrArg (fun c : Subcube (Fin 2) ↦ c 0) h; simp at h0), Subcube.dim_vertex _⟩

/-- The `1`-cell of `∂□(⊤)` on `Fin 2` obtained by fixing coordinate `i` to `b`. -/
noncomputable def hollowSquareEdge (i : Fin 2) (b : Bool) :
    (cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).DimCell 1 :=
  ⟨(⊤ : Subcube (Fin 2)).facet i b,
    mem_cubeBoundary_iff.mpr (Subcube.facet_lt_of_mem_freeSet (by simp) b),
    by have hf := (Subcube.isFiniteDim_of_finite (⊤ : Subcube (Fin 2))).dim_facet_of_mem_freeSet
        (i := i) (by simp) b
       rw [Subcube.dim_top, Fintype.card_fin] at hf; omega⟩

private theorem hollowSquareVertex_surjective
    (v : (cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).DimCell 0) :
    v = hollowSquareVertex ((v : Subcube (Fin 2)).lowerVertex 0)
      ((v : Subcube (Fin 2)).lowerVertex 1) := by
  obtain ⟨x, hx⟩ := v.isFiniteDim.dim_eq_zero_iff.mp v.dim_coe
  refine DimCell.ext (Subcube.ext fun i ↦ ?_); fin_cases i <;> simp [hollowSquareVertex, hx]

private theorem hollowSquareEdge_cases
    (e : (cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).DimCell 1) :
    e = hollowSquareEdge 1 false ∨ e = hollowSquareEdge 1 true ∨
      e = hollowSquareEdge 0 false ∨ e = hollowSquareEdge 0 true := by
  cases he0 : (e : Subcube (Fin 2)) 0 with
  | none =>
    cases he1 : (e : Subcube (Fin 2)) 1 with
    | none =>
      refine ((mem_cubeBoundary_iff.mp e.mem).ne (Subcube.ext fun i ↦ ?_)).elim
      fin_cases i
      · exact he0
      · exact he1
    | some b₁ =>
      have hsub : (e : Subcube (Fin 2)) = (⊤ : Subcube (Fin 2)).facet 1 b₁ := Subcube.ext fun i ↦ by
        fin_cases i
        · exact he0.trans ((Subcube.facet_apply_of_ne (by decide : (0 : Fin 2) ≠ 1) b₁).trans
            (Subcube.top_apply 0)).symm
        · exact he1.trans (Subcube.facet_apply_self ⊤ 1 b₁).symm
      cases b₁ <;> [exact Or.inl (DimCell.ext hsub); exact Or.inr (Or.inl (DimCell.ext hsub))]
  | some b₀ =>
    cases he1 : (e : Subcube (Fin 2)) 1 with
    | some b₁ =>
      have hempty : (e : Subcube (Fin 2)).freeSet = ∅ := by ext i; fin_cases i <;> simp [he0, he1]
      have := e.dim_coe; rw [Subcube.dim_def, hempty, Set.ncard_empty] at this; omega
    | none =>
      have hsub : (e : Subcube (Fin 2)) = (⊤ : Subcube (Fin 2)).facet 0 b₀ := Subcube.ext fun i ↦ by
        fin_cases i
        · exact he0.trans (Subcube.facet_apply_self ⊤ 0 b₀).symm
        · exact he1.trans ((Subcube.facet_apply_of_ne (by decide : (1 : Fin 2) ≠ 0) b₀).trans
            (Subcube.top_apply 1)).symm
      cases b₀ <;>
        [exact Or.inr (Or.inr (Or.inl (DimCell.ext hsub)));
         exact Or.inr (Or.inr (Or.inr (DimCell.ext hsub)))]

private theorem hollowSquareEdge_inj {i₁ i₂ : Fin 2} {b₁ b₂ : Bool} :
    hollowSquareEdge i₁ b₁ = hollowSquareEdge i₂ b₂ ↔ i₁ = i₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hi, hb⟩ ↦ by rw [hi, hb]⟩
  have hsub : (⊤ : Subcube (Fin 2)).facet i₁ b₁ = (⊤ : Subcube (Fin 2)).facet i₂ b₂ :=
    congrArg DimCell.subcube h
  by_cases hi : i₁ = i₂
  · subst hi
    have hb := congrArg (fun c : Subcube (Fin 2) ↦ c i₁) hsub
    rw [Subcube.facet_apply_self, Subcube.facet_apply_self, Option.some.injEq] at hb
    exact ⟨rfl, hb⟩
  · have h1 := congrArg (fun c : Subcube (Fin 2) ↦ c i₁) hsub
    rw [Subcube.facet_apply_self, Subcube.facet_apply_of_ne hi, Subcube.top_apply] at h1
    cases h1

private theorem hollowSquareVertex_inj {a₀ a₁ b₀ b₁ : Bool} :
    hollowSquareVertex a₀ a₁ = hollowSquareVertex b₀ b₁ ↔ a₀ = b₀ ∧ a₁ = b₁ := by
  refine ⟨fun h ↦ ?_, fun ⟨h₀, h₁⟩ ↦ by rw [h₀, h₁]⟩
  have h0 : some a₀ = some b₀ := congrArg (fun c ↦ c.subcube 0) h
  have h1 : some a₁ = some b₁ := congrArg (fun c ↦ c.subcube 1) h
  exact ⟨Option.some.inj h0, Option.some.inj h1⟩

private theorem cubicalBoundaryCell_singleton {K : CubicalComplex (Fin 2)} (R : Type v) [Ring R]
    (e : K.DimCell 1) (j : Fin 2) (hff : e.isFiniteDim.freeFinset = {j}) :
    K.cubicalBoundaryCell R e =
      Finsupp.single (facetDimCell e (hff ▸ Finset.mem_singleton_self j) true) 1 -
        Finsupp.single (facetDimCell e (hff ▸ Finset.mem_singleton_self j) false) 1 := by
  rw [cubicalBoundaryCell_def, Finset.sum_eq_single ⟨j, hff ▸ Finset.mem_singleton_self j⟩
    (fun x _ hne ↦ (hne (Subtype.ext (Finset.mem_singleton.mp (hff ▸ x.property)))).elim)
    (fun h ↦ (h (Finset.mem_attach _ _)).elim)]
  dsimp only
  rw [show coordPos e.isFiniteDim.freeFinset j = 0 by rw [hff, coordPos_singleton_self],
    pow_zero, one_smul]

private theorem cubicalBoundaryCell_edge_one (R : Type v) [Ring R] (b₁ : Bool) :
    (cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).cubicalBoundaryCell R
      (hollowSquareEdge 1 b₁) =
      Finsupp.single (hollowSquareVertex true b₁) 1 -
        Finsupp.single (hollowSquareVertex false b₁) 1 := by
  have hff : (hollowSquareEdge 1 b₁).isFiniteDim.freeFinset = {0} := by
    ext i; rw [Subcube.mem_freeFinset_iff]; fin_cases i
    · change (⊤ : Subcube (Fin 2)).facet 1 b₁ 0 = none ↔ _
      rw [Subcube.facet_apply_of_ne (by decide : (0 : Fin 2) ≠ 1), Subcube.top_apply]; simp
    · change (⊤ : Subcube (Fin 2)).facet 1 b₁ 1 = none ↔ _; rw [Subcube.facet_apply_self]; simp
  rw [cubicalBoundaryCell_singleton R _ 0 hff]
  congr 2 <;> refine DimCell.ext (Subcube.ext fun i ↦ ?_) <;> (rw [coe_facetDimCell]; fin_cases i)
  · exact Subcube.facet_apply_self _ 0 true
  · exact (Subcube.facet_apply_of_ne (by decide : (1 : Fin 2) ≠ 0) true).trans
      (Subcube.facet_apply_self ⊤ 1 b₁)
  · exact Subcube.facet_apply_self _ 0 false
  · exact (Subcube.facet_apply_of_ne (by decide : (1 : Fin 2) ≠ 0) false).trans
      (Subcube.facet_apply_self ⊤ 1 b₁)

private theorem cubicalBoundaryCell_edge_zero (R : Type v) [Ring R] (b₀ : Bool) :
    (cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).cubicalBoundaryCell R
      (hollowSquareEdge 0 b₀) =
      Finsupp.single (hollowSquareVertex b₀ true) 1 -
        Finsupp.single (hollowSquareVertex b₀ false) 1 := by
  have hff : (hollowSquareEdge 0 b₀).isFiniteDim.freeFinset = {1} := by
    ext i; rw [Subcube.mem_freeFinset_iff]; fin_cases i
    · change (⊤ : Subcube (Fin 2)).facet 0 b₀ 0 = none ↔ _; rw [Subcube.facet_apply_self]; simp
    · change (⊤ : Subcube (Fin 2)).facet 0 b₀ 1 = none ↔ _
      rw [Subcube.facet_apply_of_ne (by decide : (1 : Fin 2) ≠ 0), Subcube.top_apply]; simp
  rw [cubicalBoundaryCell_singleton R _ 1 hff]
  congr 2 <;> refine DimCell.ext (Subcube.ext fun i ↦ ?_) <;> (rw [coe_facetDimCell]; fin_cases i)
  · exact (Subcube.facet_apply_of_ne (by decide : (0 : Fin 2) ≠ 1) true).trans
      (Subcube.facet_apply_self ⊤ 0 b₀)
  · exact Subcube.facet_apply_self _ 1 true
  · exact (Subcube.facet_apply_of_ne (by decide : (0 : Fin 2) ≠ 1) false).trans
      (Subcube.facet_apply_self ⊤ 0 b₀)
  · exact Subcube.facet_apply_self _ 1 false

/-- Fundamental `1`-cycle `[(*, 0)] + [(1, *)] - [(*, 1)] - [(0, *)]` of `∂□(⊤)` on `Fin 2`. -/
noncomputable def hollowSquareCycle (R : Type v) [Ring R] :
    (cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).CubicalChain R 1 :=
  Finsupp.single (hollowSquareEdge 1 false) 1 + Finsupp.single (hollowSquareEdge 0 true) 1 -
    Finsupp.single (hollowSquareEdge 1 true) 1 - Finsupp.single (hollowSquareEdge 0 false) 1

private theorem cubicalBoundary_hollowSquareCycle (R : Type v) [Ring R] :
    (cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).cubicalBoundary R 0
      (hollowSquareCycle R) = 0 := by
  simp only [hollowSquareCycle, map_sub, map_add, cubicalBoundary_single, one_smul,
    cubicalBoundaryCell_edge_one, cubicalBoundaryCell_edge_zero]; abel

private theorem eval_four_vertices {R : Type v} [Ring R] (a₀₀ a₁₀ a₀₁ a₁₁ : R) (b₀ b₁ : Bool) :
    (Finsupp.single (hollowSquareVertex false false) a₀₀ +
      Finsupp.single (hollowSquareVertex true false) a₁₀ +
      Finsupp.single (hollowSquareVertex false true) a₀₁ +
      Finsupp.single (hollowSquareVertex true true) a₁₁) (hollowSquareVertex b₀ b₁) =
    match b₀, b₁ with
    | false, false => a₀₀ | true, false => a₁₀ | false, true => a₀₁ | true, true => a₁₁ := by
  cases b₀ <;> cases b₁ <;> simp [hollowSquareVertex_inj]

private theorem eval_four_edges {R : Type v} [Ring R] (r₁ r₂ r₃ r₄ : R) (i : Fin 2) (b : Bool) :
    (Finsupp.single (hollowSquareEdge 1 false) r₁ +
      Finsupp.single (hollowSquareEdge 0 true) r₂ +
      Finsupp.single (hollowSquareEdge 1 true) r₃ +
      Finsupp.single (hollowSquareEdge 0 false) r₄) (hollowSquareEdge i b) =
    if i = 1 then (if b then r₃ else r₁) else (if b then r₂ else r₄) := by
  fin_cases i <;> cases b <;> simp [hollowSquareEdge_inj]

/-- `R`-linear isomorphism `ker ∂_0 ≃ₗ[R] R` on `1`-chains of `∂□(⊤)` on `Fin 2`. -/
noncomputable def hollowSquareKerOneEquiv (R : Type v) [Ring R] :
    (LinearMap.ker
      ((cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).cubicalOutBoundary
        R 1) : Type v) ≃ₗ[R] R where
  toFun z := z.val (hollowSquareEdge 1 false)
  invFun r := ⟨r • hollowSquareCycle R, by
    change (cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).cubicalBoundary
      R 0 (r • hollowSquareCycle R) = 0
    rw [map_smul, cubicalBoundary_hollowSquareCycle, smul_zero]⟩
  left_inv := fun ⟨γ, hγ⟩ ↦ Subtype.ext (by
    let S1 := cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)
    have hdecomp (η : S1.CubicalChain R 1) :
        η = Finsupp.single (hollowSquareEdge 1 false) (η (hollowSquareEdge 1 false)) +
            Finsupp.single (hollowSquareEdge 0 true) (η (hollowSquareEdge 0 true)) +
            Finsupp.single (hollowSquareEdge 1 true) (η (hollowSquareEdge 1 true)) +
            Finsupp.single (hollowSquareEdge 0 false) (η (hollowSquareEdge 0 false)) := by
      ext e; rcases hollowSquareEdge_cases e with rfl | rfl | rfl | rfl <;>
        (rw [eval_four_edges]; simp)
    have hγ0 : S1.cubicalBoundary R 0 γ = 0 := hγ
    have hγ_bd :
        Finsupp.single (hollowSquareVertex false false)
          (-γ (hollowSquareEdge 1 false) - γ (hollowSquareEdge 0 false)) +
        Finsupp.single (hollowSquareVertex true false)
          (γ (hollowSquareEdge 1 false) - γ (hollowSquareEdge 0 true)) +
        Finsupp.single (hollowSquareVertex false true)
          (-γ (hollowSquareEdge 1 true) + γ (hollowSquareEdge 0 false)) +
        Finsupp.single (hollowSquareVertex true true)
          (γ (hollowSquareEdge 0 true) + γ (hollowSquareEdge 1 true)) = 0 := by
      rw [← hγ0]; conv_rhs => rw [hdecomp γ]
      rw [map_add, map_add, map_add, cubicalBoundary_single, cubicalBoundary_single,
        cubicalBoundary_single, cubicalBoundary_single, cubicalBoundaryCell_edge_one,
        cubicalBoundaryCell_edge_zero, cubicalBoundaryCell_edge_one, cubicalBoundaryCell_edge_zero]
      simp only [smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_sub,
        Finsupp.single_add, Finsupp.single_neg]; abel
    have hv10 : γ (hollowSquareEdge 1 false) - γ (hollowSquareEdge 0 true) = 0 := by
      have h := congrArg (fun f ↦ f (hollowSquareVertex true false)) hγ_bd
      rwa [eval_four_vertices, FunLike.coe_zero, Pi.zero_apply] at h
    have hv11 : γ (hollowSquareEdge 0 true) + γ (hollowSquareEdge 1 true) = 0 := by
      have h := congrArg (fun f ↦ f (hollowSquareVertex true true)) hγ_bd
      rwa [eval_four_vertices, FunLike.coe_zero, Pi.zero_apply] at h
    have hv01 : -γ (hollowSquareEdge 1 true) + γ (hollowSquareEdge 0 false) = 0 := by
      have h := congrArg (fun f ↦ f (hollowSquareVertex false true)) hγ_bd
      rwa [eval_four_vertices, FunLike.coe_zero, Pi.zero_apply] at h
    have hr2 : γ (hollowSquareEdge 0 true) = γ (hollowSquareEdge 1 false) :=
      (sub_eq_zero.mp hv10).symm
    have hr3 : γ (hollowSquareEdge 1 true) = -γ (hollowSquareEdge 1 false) :=
      hr2 ▸ eq_neg_of_add_eq_zero_right hv11
    have hr4 : γ (hollowSquareEdge 0 false) = -γ (hollowSquareEdge 1 false) := by
      rw [hr3, neg_neg] at hv01; exact eq_neg_of_add_eq_zero_right hv01
    dsimp only [hollowSquareCycle]; rw [smul_sub, smul_sub, smul_add]
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one]; conv_rhs => rw [hdecomp γ]
    rw [hr2, hr3, hr4, Finsupp.single_neg, Finsupp.single_neg]; abel)
  right_inv r := by dsimp only [hollowSquareCycle]; simp [hollowSquareEdge_inj]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Explicit `R`-linear isomorphism `H_1(∂□(⊤); R) ≃ₗ[R] R` for the hollow square on `Fin 2` over
any associative unital ring `R`, evaluating `1`-cycles at the bottom edge `(*, 0)`. -/
noncomputable def hollowSquareHomologyOneEquiv (R : Type v) [Ring R] :
    (cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).CubicalHomology R 1
      ≃ₗ[R] R :=
  let S1 := cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)
  have hempty2 : IsEmpty (S1.DimCell 2) := ⟨fun c ↦ by
    have hlt := (Subcube.isFiniteDim_of_finite (⊤ : Subcube (Fin 2))).dim_lt_of_lt
      (mem_cubeBoundary_iff.mp c.mem)
    rw [Subcube.dim_top, Fintype.card_fin, c.dim_coe] at hlt; omega⟩
  have : Subsingleton (S1.CubicalChain R 2) := inferInstance
  have hbot : (LinearMap.range (S1.cubicalBoundary R 1)).comap
      (LinearMap.ker (S1.cubicalOutBoundary R 1)).subtype = ⊥ := by
    rw [eq_bot_iff]; rintro ⟨z, _⟩ ⟨w, hw⟩
    rw [Subsingleton.elim w 0, map_zero] at hw
    exact (Submodule.mem_bot R).mpr (Subtype.ext hw.symm)
  (Submodule.Quotient.equiv _ ⊥ (hollowSquareKerOneEquiv R)
    (by rw [hbot, Submodule.map_bot])).trans (Submodule.quotEquivOfEqBot ⊥ rfl)

/-- Exactness `im ∂_0 = ker ε` on `0`-chains of the hollow square `∂□(⊤)` on `Fin 2`. -/
theorem range_cubicalBoundary_zero_hollowSquare (R : Type v) [Ring R] :
    LinearMap.range
      ((cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).cubicalBoundary R 0) =
    LinearMap.ker
      ((cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).augmentation R) := by
  let S1 := cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)
  refine le_antisymm (LinearMap.range_le_ker_iff.mpr (S1.augmentation_comp_cubicalBoundary R)) ?_
  intro α hα; rw [LinearMap.mem_ker] at hα
  have hα_decomp : α =
      Finsupp.single (hollowSquareVertex false false) (α (hollowSquareVertex false false)) +
      Finsupp.single (hollowSquareVertex true false) (α (hollowSquareVertex true false)) +
      Finsupp.single (hollowSquareVertex false true) (α (hollowSquareVertex false true)) +
      Finsupp.single (hollowSquareVertex true true) (α (hollowSquareVertex true true)) := by
    ext v; rw [hollowSquareVertex_surjective v, eval_four_vertices]
    cases (v : Subcube (Fin 2)).lowerVertex 0 <;> cases (v : Subcube (Fin 2)).lowerVertex 1 <;> rfl
  have haug : S1.augmentation R α =
      α (hollowSquareVertex false false) + α (hollowSquareVertex true false) +
        α (hollowSquareVertex false true) + α (hollowSquareVertex true true) := by
    conv_lhs => rw [hα_decomp]; simp [map_add]
  rw [haug] at hα
  refine ⟨Finsupp.single (hollowSquareEdge 1 false)
      (α (hollowSquareVertex true false) + α (hollowSquareVertex true true)) +
    Finsupp.single (hollowSquareEdge 0 true) (α (hollowSquareVertex true true)) +
    Finsupp.single (hollowSquareEdge 0 false) (α (hollowSquareVertex false true)), ?_⟩
  rw [map_add, map_add, cubicalBoundary_single, cubicalBoundary_single, cubicalBoundary_single,
    cubicalBoundaryCell_edge_one, cubicalBoundaryCell_edge_zero, cubicalBoundaryCell_edge_zero]
  simp only [smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_add]
  have h00 : α (hollowSquareVertex false false) =
      -(α (hollowSquareVertex true false) + α (hollowSquareVertex false true) +
        α (hollowSquareVertex true true)) :=
    eq_neg_of_add_eq_zero_left (by rw [← hα]; abel)
  conv_rhs => rw [hα_decomp, h00]
  simp only [Finsupp.single_neg, Finsupp.single_add]; abel

/-- Explicit `R`-linear isomorphism `H_0(∂□(⊤); R) ≃ₗ[R] R` for the hollow square on `Fin 2` over
any associative unital ring `R`, induced by `augmentation`. -/
noncomputable def hollowSquareHomologyZeroEquiv (R : Type v) [Ring R] :
    (cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).CubicalHomology R 0
      ≃ₗ[R] R :=
  homologyZeroEquivOfRangeEqKerAugmentation R (hollowSquareVertex false false)
    (range_cubicalBoundary_zero_hollowSquare R)

/-- Over any division ring `D`, the hollow square `∂□(⊤)` on `Fin 2` has `β_0 = 1`. -/
@[simp, grind =]
theorem bettiNumber_hollowSquare_zero (D : Type v) [DivisionRing D] :
    (cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).bettiNumber D 0 = 1 := by
  rw [bettiNumber_def, (hollowSquareHomologyZeroEquiv D).finrank_eq, Module.finrank_self]

/-- Over any division ring `D`, the hollow square `∂□(⊤)` on `Fin 2` has `β_1 = 1`. -/
@[simp, grind =]
theorem bettiNumber_hollowSquare_one (D : Type v) [DivisionRing D] :
    (cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).bettiNumber D 1 = 1 := by
  rw [bettiNumber_def, (hollowSquareHomologyOneEquiv D).finrank_eq, Module.finrank_self]

/-- Over any division ring `D`, the solid square `□(⊤)` on `Fin 2` has `β_1 = 0`. -/
@[simp, grind =]
theorem bettiNumber_solidSquare_one (D : Type v) [DivisionRing D] :
    (cube (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).bettiNumber D 1 = 0 := by
  have : Subsingleton
      ((cube (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).CubicalHomology D 1) :=
    subsingleton_cubicalHomology_cube_succ ⊤ (Subcube.isFiniteDim_of_finite ⊤) D 0
  rw [bettiNumber_def]; exact Module.finrank_zero_of_subsingleton

/-- Non-vacuity witness on `Fin 2`: there exists a cubical complex on `Fin 2` with positive first
Betti number over `D` (namely the hollow square `∂□(⊤)`). -/
theorem exists_bettiNumber_one_pos_fin_two (D : Type v) [DivisionRing D] :
    ∃ K : CubicalComplex (Fin 2), 0 < K.bettiNumber D 1 :=
  ⟨cubeBoundary ⊤ (Subcube.isFiniteDim_of_finite ⊤), by simp⟩

/-- Non-tautology witness on `Fin 2`: there exists a nonempty cubical complex on `Fin 2` with
vanishing first Betti number over `D` (namely the solid square `□(⊤)`). -/
theorem exists_bettiNumber_one_eq_zero_fin_two (D : Type v) [DivisionRing D] :
    ∃ K : CubicalComplex (Fin 2), K ≠ ⊥ ∧ K.bettiNumber D 1 = 0 :=
  ⟨cube ⊤ (Subcube.isFiniteDim_of_finite ⊤),
    fun h ↦ notMem_bot (h ▸ self_mem_cube ⊤ (Subcube.isFiniteDim_of_finite ⊤)),
    bettiNumber_solidSquare_one D⟩
end HollowSquareWitnesses
end CubicalComplex
