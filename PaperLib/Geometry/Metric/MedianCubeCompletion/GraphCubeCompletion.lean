module

public import PaperLib.Geometry.Metric.MedianCubeCompletion.GroupAction

/-!
# Intrinsic Piecewise-Euclidean Cube Completion of an Arbitrary Graph

This module constructs the canonical piecewise-Euclidean cube completion
`PaperLib.SimpleGraph.CubeCompletion G` of an arbitrary simple graph `G : SimpleGraph V`
(in any universe), proved under standard Lean axioms:

- **Induced cubes and product weights** (`PaperLib.SimpleGraph.IsInducedCube`,
  `PaperLib.SimpleGraph.cubeProdWeight`, `PaperLib.SimpleGraph.cubePoint`): an induced $n$-cube
  is an injection `(Fin n → Bool) ↪ V` matching adjacency in `G` with single-coordinate flips;
  points of $[0, 1]^n$ embed without quotients as finitely supported product probability weights
  on `V`.
- **Cube completion and cube-chain metric** (`PaperLib.SimpleGraph.CubeCompletion`,
  `PaperLib.SimpleGraph.CubeCompletion.vertex`, `PaperLib.SimpleGraph.CubeCompletion.supp`,
  `PaperLib.SimpleGraph.CubeCompletion.CubeStep`, `PaperLib.SimpleGraph.CubeCompletion.HasChain`,
  `PaperLib.SimpleGraph.CubeCompletion.chainDist`): intrinsic piecewise-Euclidean chain metric over
  common induced cubes.
- **$1$-Lipschitz vertex heights and local edge coordinates**
  (`PaperLib.SimpleGraph.CubeCompletion.edgeCoord`,
  `PaperLib.SimpleGraph.CubeCompletion.vertexHeight`,
  `PaperLib.SimpleGraph.CubeCompletion.abs_vertexHeight_sub_le_chainDist`,
  `PaperLib.SimpleGraph.CubeCompletion.abs_edgeCoord_sub_le_of_hasChain`): intrinsic $1$-Lipschitz
  functions proving definiteness of `chainDist` and yielding
  `PaperLib.SimpleGraph.cubeCompletionMetricSpace` for every connected simple graph `G` (without
  local-finiteness or dimension bounds).

## Main declarations

- `PaperLib.SimpleGraph.IsInducedCube`, `PaperLib.SimpleGraph.isInducedCube_def`,
  `PaperLib.SimpleGraph.cubeProdWeight`, `PaperLib.SimpleGraph.cubePoint`,
  `PaperLib.SimpleGraph.cubePoint_injective`.
- `PaperLib.SimpleGraph.CubeCompletion`, `PaperLib.SimpleGraph.CubeCompletion.supp`,
  `PaperLib.SimpleGraph.CubeCompletion.vertex`, `PaperLib.SimpleGraph.CubeCompletion.CubeStep`,
  `PaperLib.SimpleGraph.CubeCompletion.HasChain`, `PaperLib.SimpleGraph.CubeCompletion.chainDist`.
- `PaperLib.SimpleGraph.CubeCompletion.relCoord`, `PaperLib.SimpleGraph.CubeCompletion.edgeCoord`,
  `PaperLib.SimpleGraph.CubeCompletion.vertexHeight`,
  `PaperLib.SimpleGraph.CubeCompletion.abs_vertexHeight_sub_le_chainDist`,
  `PaperLib.SimpleGraph.CubeCompletion.abs_edgeCoord_sub_le_of_hasChain`,
  `PaperLib.SimpleGraph.CubeCompletion.exists_minimal_cube`,
  `PaperLib.SimpleGraph.cubeCompletionMetricSpace`.

## References

- V. Chepoi, *Graphs of Some CAT(0) Complexes*, Adv. Appl. Math. 24 (2000), 125–179.
- H.-J. Bandelt and V. Chepoi, *Metric graph theory and geometry: a survey*, Contemp. Math. 453
  (2008), 49–86.
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999.
- D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, AMS, 2001.
-/

public section

open Set
open scoped BigOperators

namespace PaperLib.SimpleGraph

section GraphCubeCompletion
universe u
variable {V : Type u} (G : _root_.SimpleGraph V)

/-- An injection `φ : (Fin n → Bool) ↪ V` is an *induced $n$-cube* of `G` if `G`-adjacency on
the image of `φ` matches single-coordinate flips in `{false, true} ^ Fin n`. -/
@[expose] def IsInducedCube {n : ℕ} (φ : (Fin n → Bool) ↪ V) : Prop :=
  ∀ a b : Fin n → Bool, G.Adj (φ a) (φ b) ↔ ∃ i : Fin n, b = PaperLib.CubicalComplex.flipCoord a i

lemma isInducedCube_def {n : ℕ} (φ : (Fin n → Bool) ↪ V) :
    IsInducedCube G φ =
      (∀ a b : Fin n → Bool,
        G.Adj (φ a) (φ b) ↔ ∃ i : Fin n, b = PaperLib.CubicalComplex.flipCoord a i) :=
  rfl

/-- Product probability weight of coordinate vector `t : Fin n → ℝ` at cube corner
`a : Fin n → Bool`. -/
@[expose] def cubeProdWeight {n : ℕ} (t : Fin n → ℝ) (a : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if a i then t i else 1 - t i

lemma cubeProdWeight_def {n : ℕ} (t : Fin n → ℝ) (a : Fin n → Bool) :
    cubeProdWeight t a = ∏ i : Fin n, if a i then t i else 1 - t i := rfl

/-- Pushforward of `cubeProdWeight t` along a cube embedding `φ : (Fin n → Bool) ↪ V`, set to `0`
outside `Set.range φ`. -/
@[expose] noncomputable def cubePoint {n : ℕ} (φ : (Fin n → Bool) ↪ V) (t : Fin n → ℝ) :
    V → ℝ :=
  fun v ↦ @dite _ (v ∈ Set.range φ) (Classical.propDecidable _)
    (fun hv ↦ cubeProdWeight t hv.choose) (fun _ ↦ 0)

variable {G}

@[simp] lemma cubePoint_apply_eq {n : ℕ} (φ : (Fin n → Bool) ↪ V) (t : Fin n → ℝ)
    (a : Fin n → Bool) : cubePoint φ t (φ a) = cubeProdWeight t a := by
  have hmem : φ a ∈ Set.range φ := ⟨a, rfl⟩
  dsimp only [cubePoint]
  rw [dite_eq_left hmem]
  congr 1
  exact φ.injective hmem.choose_spec

lemma cubePoint_apply_of_not_mem {n : ℕ} (φ : (Fin n → Bool) ↪ V) (t : Fin n → ℝ)
    {v : V} (hv : v ∉ Set.range φ) : cubePoint φ t v = 0 := by
  dsimp only [cubePoint]; exact dite_eq_right hv

lemma sum_cubeProdWeight {n : ℕ} (t : Fin n → ℝ) :
    ∑ a : Fin n → Bool, cubeProdWeight t a = 1 := by
  have h := Fintype.prod_sum (fun (i : Fin n) (b : Bool) ↦ if b then t i else 1 - t i)
  simpa [cubeProdWeight] using h.symm

lemma cubeProdWeight_nonneg {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1)
    (a : Fin n → Bool) : 0 ≤ cubeProdWeight t a :=
  Finset.prod_nonneg fun i _ ↦ by
    cases a i
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [(ht i).2]
    · simp only [↓reduceIte]; exact (ht i).1

private lemma finset_prod_pos_of_nonneg {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hnn : ∀ i ∈ s, 0 ≤ f i) (hpos : 0 < ∏ i ∈ s, f i) {i : ι} (hi : i ∈ s) :
    0 < f i := by
  rcases lt_or_eq_of_le (hnn i hi) with hlt | heq
  · exact hlt
  · exfalso; rw [Finset.prod_eq_zero hi heq.symm] at hpos; linarith

lemma cubeProdWeight_pos_iff {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1)
    (a : Fin n → Bool) :
    0 < cubeProdWeight t a ↔ ∀ i, (t i = 0 → a i = false) ∧ (t i = 1 → a i = true) := by
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ if a i then t i else 1 - t i := fun i _ ↦ by
    cases a i
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [(ht i).2]
    · simp only [↓reduceIte]; exact (ht i).1
  constructor
  · intro h i
    have hi := finset_prod_pos_of_nonneg hnn h (Finset.mem_univ i)
    cases ha : a i <;> rw [ha] at hi <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi
    · exact ⟨fun _ ↦ rfl, fun h1 ↦ by linarith⟩
    · exact ⟨fun h0 ↦ by linarith, fun _ ↦ rfl⟩
  · intro h
    refine Finset.prod_pos fun i _ ↦ ?_
    have ⟨h0, h1⟩ := h i
    have hti := ht i
    cases ha : a i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_contra hle; have : t i = 1 := by linarith [hti.2]
      exact Bool.false_ne_true (ha.symm.trans (h1 this))
    · simp only [↓reduceIte]
      by_contra hle; have : t i = 0 := by linarith [hti.1]
      exact Bool.false_ne_true.symm (ha.symm.trans (h0 this))

lemma cubeProdWeight_pos_iff_rel {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1)
    (a : Fin n → Bool) :
    0 < cubeProdWeight t a ↔ ∀ i, (if a i then 1 - t i else t i) < 1 := by
  rw [cubeProdWeight_pos_iff ht]
  constructor
  · intro h i; have ⟨h0, h1⟩ := h i; have hti := ht i
    cases ha : a i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_contra hge; have : t i = 1 := by linarith [hti.2]
      exact Bool.false_ne_true (ha.symm.trans (h1 this))
    · simp only [↓reduceIte]
      by_contra hge; have : t i = 0 := by linarith [hti.1]
      exact Bool.false_ne_true.symm (ha.symm.trans (h0 this))
  · intro h i; have hi := h i
    cases ha : a i <;> rw [ha] at hi <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi
    · exact ⟨fun _ ↦ rfl, fun h1 ↦ by linarith⟩
    · exact ⟨fun h0 ↦ by linarith, fun _ ↦ rfl⟩

private lemma sum_cubeProdWeight_coord {n : ℕ} (t : Fin n → ℝ) (i : Fin n) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool ↦ a i = true), cubeProdWeight t a = t i := by
  let e : {a : Fin n → Bool // a i = true} ≃ ({j : Fin n // j ≠ i} → Bool) :=
    { toFun := fun a j ↦ a.val j.val
      invFun := fun f ↦ ⟨fun j ↦ if hj : j = i then true else f ⟨j, hj⟩, by simp⟩
      left_inv := fun ⟨a, ha⟩ ↦ Subtype.ext (funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp [ha]
        · simp [hj])
      right_inv := fun f ↦ funext fun ⟨j, hj⟩ ↦ by simp [hj] }
  have hsub : ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool ↦ a i = true), cubeProdWeight t a =
      ∑ a : {a : Fin n → Bool // a i = true}, cubeProdWeight t a.val :=
    Finset.sum_subtype (Finset.univ.filter fun a : Fin n → Bool ↦ a i = true)
      (fun _ ↦ by simp) (fun a ↦ cubeProdWeight t a)
  rw [hsub]
  have h1 : ∀ a : {a : Fin n → Bool // a i = true},
      cubeProdWeight t a.val = t i * ∏ j : {j : Fin n // j ≠ i},
        if e a j then t j.val else 1 - t j.val := by
    intro ⟨a, ha⟩
    unfold cubeProdWeight
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    dsimp only
    simp only [ha, ↓reduceIte]
    congr 1
    exact Finset.prod_subtype (Finset.univ.erase i) (fun _ ↦ by simp)
      (fun j ↦ if a j then t j else 1 - t j)
  simp_rw [h1, ← Finset.mul_sum]
  have hsum : (∑ a : {a : Fin n → Bool // a i = true},
      ∏ j : {j : Fin n // j ≠ i}, if e a j then t j.val else 1 - t j.val) = 1 := by
    rw [Fintype.sum_equiv e _ (fun f ↦ ∏ j : {j : Fin n // j ≠ i},
      if f j then t j.val else 1 - t j.val) (fun _ ↦ rfl)]
    simpa using (Fintype.prod_sum
      (fun (j : {j : Fin n // j ≠ i}) (b : Bool) ↦ if b then t j.val else 1 - t j.val)).symm
  rw [hsum, mul_one]

/-- `cubePoint φ` is injective on coordinate vectors `Fin n → ℝ`. -/
theorem cubePoint_injective {n : ℕ} (φ : (Fin n → Bool) ↪ V) {t s : Fin n → ℝ}
    (h : cubePoint φ t = cubePoint φ s) : t = s := by
  funext i
  rw [← sum_cubeProdWeight_coord t i, ← sum_cubeProdWeight_coord s i]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have := congrFun h (φ a)
  simpa only [cubePoint_apply_eq] using this

/-- The intrinsic piecewise-Euclidean *cube completion* `CubeCompletion G` of an arbitrary simple
graph `G`: points are finitely supported product probability weights `weight : V → ℝ` lying in
some induced Euclidean hypercube `[0, 1]^n` of `G`. -/
@[ext]
structure CubeCompletion (G : _root_.SimpleGraph V) where
  /-- Probability weights on vertices of `G`. -/
  weight : V → ℝ
  /-- Witness that `weight` is the product measure of a point in some induced hypercube of `G`. -/
  exists_cube : ∃ (n : ℕ) (φ : (Fin n → Bool) ↪ V) (t : Fin n → ℝ),
    IsInducedCube G φ ∧ (∀ i, t i ∈ Icc (0 : ℝ) 1) ∧ weight = cubePoint φ t

namespace CubeCompletion

/-- The vertex support of `x : CubeCompletion G`, i.e. the vertex set of its minimal induced cube.
-/
@[expose] def supp (x : CubeCompletion G) : Set V := { v : V | 0 < x.weight v }

@[simp] lemma mem_supp_iff {x : CubeCompletion G} {v : V} :
    v ∈ x.supp ↔ 0 < x.weight v := Iff.rfl

/-- Canonical embedding of a vertex `v : V` into `CubeCompletion G`. -/
@[expose] noncomputable def vertex (v : V) : CubeCompletion G where
  weight := cubePoint
    ⟨fun (_ : Fin 0 → Bool) ↦ v, fun _ _ _ ↦ funext fun i ↦ i.elim0⟩ Fin.elim0
  exists_cube := ⟨0, ⟨fun _ ↦ v, fun _ _ _ ↦ funext fun i ↦ i.elim0⟩, Fin.elim0,
    fun _ _ ↦ ⟨fun h ↦ absurd h (G.loopless.irrefl v), fun ⟨i, _⟩ ↦ i.elim0⟩,
    fun i ↦ i.elim0, rfl⟩

@[simp] lemma vertex_weight_self (v : V) : (vertex (G := G) v).weight v = 1 := by
  let φ₀ : (Fin 0 → Bool) ↪ V := ⟨fun _ ↦ v, fun _ _ _ ↦ funext fun i ↦ i.elim0⟩
  have h := cubePoint_apply_eq φ₀ Fin.elim0 Fin.elim0
  rw [show cubeProdWeight Fin.elim0 Fin.elim0 = 1 by simp [cubeProdWeight]] at h
  exact h

lemma vertex_weight_of_ne {u v : V} (h : u ≠ v) : (vertex (G := G) u).weight v = 0 := by
  change cubePoint _ Fin.elim0 v = 0
  exact cubePoint_apply_of_not_mem _ _ fun ⟨_, ha⟩ ↦ h ha

@[simp] lemma supp_vertex (v : V) : (vertex (G := G) v).supp = {v} := by
  ext w; simp only [mem_supp_iff, mem_singleton_iff]
  by_cases hw : w = v
  · subst hw; simp
  · rw [vertex_weight_of_ne (Ne.symm hw)]; simp [hw]

lemma vertex_injective : Function.Injective (vertex (G := G)) := fun u v huv ↦ by
  have := congrArg (fun x : CubeCompletion G ↦ x.weight u) huv
  rw [vertex_weight_self] at this
  by_contra hne
  rw [vertex_weight_of_ne (Ne.symm hne)] at this
  norm_num at this

/-- Two points `x, y : CubeCompletion G` lie in a common induced cube with Euclidean step length
`r` witnessed by `(n, φ, tx, ty)`. -/
@[expose] def CubeStep (x y : CubeCompletion G) (r : ℝ) : Prop :=
  ∃ (n : ℕ) (φ : (Fin n → Bool) ↪ V) (tx ty : Fin n → ℝ),
    IsInducedCube G φ ∧ (∀ i, tx i ∈ Icc (0 : ℝ) 1) ∧
    (∀ i, ty i ∈ Icc (0 : ℝ) 1) ∧
    x.weight = cubePoint φ tx ∧ y.weight = cubePoint φ ty ∧
    r = Real.sqrt (∑ i : Fin n, (tx i - ty i) ^ 2)

lemma cubeStep_nonneg {x y : CubeCompletion G} {r : ℝ} (h : CubeStep x y r) : 0 ≤ r := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := h; exact Real.sqrt_nonneg _

lemma cubeStep_refl (x : CubeCompletion G) : CubeStep x x 0 := by
  obtain ⟨n, φ, t, hφ, ht, hx⟩ := x.exists_cube
  exact ⟨n, φ, t, t, hφ, ht, ht, hx, hx, by simp⟩

lemma cubeStep_symm {x y : CubeCompletion G} {r : ℝ} (h : CubeStep x y r) : CubeStep y x r := by
  obtain ⟨n, φ, tx, ty, hφ, htx, hty, hx, hy, rfl⟩ := h
  refine ⟨n, φ, ty, tx, hφ, hty, htx, hy, hx, ?_⟩
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Inductive predicate witnessing a finite cube-chain from `x` to `y` of total length `L`. -/
inductive HasChain : CubeCompletion G → CubeCompletion G → ℝ → Prop
  | refl (x : CubeCompletion G) : HasChain x x 0
  | cons {x y z : CubeCompletion G} {r L : ℝ} (hstep : CubeStep x y r)
      (hrest : HasChain y z L) : HasChain x z (r + L)

lemma HasChain.nonneg {x y : CubeCompletion G} {L : ℝ} (h : HasChain x y L) : 0 ≤ L := by
  induction h with
  | refl _ => exact le_rfl
  | cons hs _ ih => exact add_nonneg (cubeStep_nonneg hs) ih

lemma HasChain.single {x y : CubeCompletion G} {r : ℝ} (h : CubeStep x y r) : HasChain x y r := by
  simpa using HasChain.cons h (HasChain.refl y)

lemma HasChain.trans {x y z : CubeCompletion G} {L₁ L₂ : ℝ}
    (h₁ : HasChain x y L₁) (h₂ : HasChain y z L₂) : HasChain x z (L₁ + L₂) := by
  induction h₁ with
  | refl _ => simpa using h₂
  | cons hs _ ih => rw [add_assoc]; exact .cons hs (ih h₂)

lemma HasChain.symm {x y : CubeCompletion G} {L : ℝ} (h : HasChain x y L) : HasChain y x L := by
  induction h with
  | refl _ => exact .refl _
  | cons hs _ ih => rw [add_comm]; exact ih.trans (.single (cubeStep_symm hs))

/-- Cube-chain distance on `CubeCompletion G`. -/
@[expose] noncomputable def chainDist (x y : CubeCompletion G) : ℝ :=
  sInf { L : ℝ | HasChain x y L }

lemma chainDist_nonneg (x y : CubeCompletion G) : 0 ≤ chainDist x y :=
  Real.sInf_nonneg fun _ h ↦ h.nonneg

lemma chainDist_le_of_hasChain {x y : CubeCompletion G} {L : ℝ} (h : HasChain x y L) :
    chainDist x y ≤ L :=
  csInf_le ⟨0, fun _ h' ↦ h'.nonneg⟩ h

lemma chainDist_self (x : CubeCompletion G) : chainDist x x = 0 :=
  le_antisymm (chainDist_le_of_hasChain (.refl x)) (chainDist_nonneg x x)

lemma chainDist_comm (x y : CubeCompletion G) : chainDist x y = chainDist y x := by
  unfold chainDist
  congr 1; ext L; exact ⟨HasChain.symm, HasChain.symm⟩

lemma vertex_weight_eq_cubePoint {n : ℕ} (φ : (Fin n → Bool) ↪ V) (a : Fin n → Bool) :
    (vertex (G := G) (φ a)).weight = cubePoint φ (fun i ↦ if a i then 1 else 0) := by
  ext v
  by_cases hv : v = φ a
  · subst hv; rw [vertex_weight_self, cubePoint_apply_eq]
    unfold cubeProdWeight; exact (Finset.prod_eq_one fun i _ ↦ by cases ha : a i <;> simp [ha]).symm
  · rw [vertex_weight_of_ne (Ne.symm hv)]
    by_cases hmem : v ∈ Set.range φ
    · obtain ⟨b, rfl⟩ := hmem
      rw [cubePoint_apply_eq]; unfold cubeProdWeight
      have hne : b ≠ a := fun h ↦ hv (congrArg φ h)
      obtain ⟨i, hi⟩ : ∃ i, b i ≠ a i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
      cases hb : b i <;> cases ha : a i <;> simp_all
    · exact (cubePoint_apply_of_not_mem φ _ hmem).symm

lemma exists_hasChain_vertex_of_mem_range {n : ℕ} {φ : (Fin n → Bool) ↪ V}
    (hφ : IsInducedCube G φ) {t : Fin n → ℝ} (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1)
    {x : CubeCompletion G} (hx : x.weight = cubePoint φ t) (a : Fin n → Bool) :
    HasChain x (vertex (G := G) (φ a)) (Real.sqrt (∑ i : Fin n,
      (t i - if a i then (1 : ℝ) else 0) ^ 2)) :=
  .single ⟨n, φ, t, fun i ↦ if a i then 1 else 0, hφ, ht,
    fun i ↦ by cases ha : a i <;> simp [ha], hx, vertex_weight_eq_cubePoint φ a, rfl⟩

lemma hasChain_vertex_of_adj {u v : V} (h : G.Adj u v) :
    HasChain (vertex (G := G) u) (vertex (G := G) v) 1 := by
  let f : (Fin 1 → Bool) → V := fun a ↦ if a 0 then v else u
  have hf_inj : Function.Injective f := fun a b hab ↦ funext fun i ↦ by
    rw [Subsingleton.elim i 0]
    cases ha : a 0 <;> cases hb : b 0 <;>
      simp only [f, ha, hb, Bool.false_eq_true, ↓reduceIte] at hab
    · rfl
    · exact absurd hab h.ne
    · exact absurd hab h.ne.symm
    · rfl
  let φ : (Fin 1 → Bool) ↪ V := ⟨f, hf_inj⟩
  have hφ_app : ∀ a, φ a = if a 0 then v else u := fun _ ↦ rfl
  have hφ : IsInducedCube G φ := fun a b ↦ by
    rw [hφ_app, hφ_app]
    cases ha : a 0 <;> cases hb : b 0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨fun h' ↦ absurd h' (G.loopless.irrefl u), fun ⟨i, hi⟩ ↦ by
        have := congrFun hi 0; rw [Subsingleton.elim i 0] at this; simp [ha, hb] at this⟩
    · exact ⟨fun _ ↦ ⟨0, funext fun i ↦ by rw [Subsingleton.elim i 0]; simp [ha, hb]⟩,
        fun _ ↦ h⟩
    · exact ⟨fun _ ↦ ⟨0, funext fun i ↦ by rw [Subsingleton.elim i 0]; simp [ha, hb]⟩,
        fun _ ↦ h.symm⟩
    · exact ⟨fun h' ↦ absurd h' (G.loopless.irrefl v), fun ⟨i, hi⟩ ↦ by
        have := congrFun hi 0; rw [Subsingleton.elim i 0] at this; simp [ha, hb] at this⟩
  have h0 : (vertex (G := G) u).weight = cubePoint φ (fun _ ↦ 0) := by
    have := vertex_weight_eq_cubePoint (G := G) φ (fun _ ↦ false)
    simpa [hφ_app] using this
  have h1 : (vertex (G := G) v).weight = cubePoint φ (fun _ ↦ 1) := by
    have := vertex_weight_eq_cubePoint (G := G) φ (fun _ ↦ true)
    simpa [hφ_app] using this
  exact .single ⟨1, φ, fun _ ↦ 0, fun _ ↦ 1, hφ, fun _ ↦ left_mem_Icc.2 zero_le_one,
    fun _ ↦ right_mem_Icc.2 zero_le_one, h0, h1, by simp⟩

lemma exists_hasChain_of_connected (hconn : G.Connected) (x y : CubeCompletion G) :
    ∃ L, HasChain x y L := by
  obtain ⟨nx, φx, tx, hφx, htx, hx⟩ := x.exists_cube
  obtain ⟨ny, φy, ty, hφy, hty, hy⟩ := y.exists_cube
  have hx0 := exists_hasChain_vertex_of_mem_range hφx htx hx (fun _ ↦ false)
  have hy0 := exists_hasChain_vertex_of_mem_range hφy hty hy (fun _ ↦ false)
  obtain ⟨p⟩ := hconn (φx (fun _ ↦ false)) (φy (fun _ ↦ false))
  have hwalk : ∀ {a b : V}, G.Walk a b →
      ∃ L, HasChain (vertex (G := G) a) (vertex (G := G) b) L := by
    intro a b q; induction q with
    | nil => exact ⟨0, .refl _⟩
    | cons hadj _ ih =>
      obtain ⟨L, hL⟩ := ih
      exact ⟨1 + L, (hasChain_vertex_of_adj hadj).trans hL⟩
  obtain ⟨Lw, hLw⟩ := hwalk p
  exact ⟨_, (hx0.trans hLw).trans hy0.symm⟩

lemma chainDist_triangle (hconn : G.Connected) (x y z : CubeCompletion G) :
    chainDist x z ≤ chainDist x y + chainDist y z := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hne1 : {L | HasChain x y L}.Nonempty := exists_hasChain_of_connected hconn x y
  have hne2 : {L | HasChain y z L}.Nonempty := exists_hasChain_of_connected hconn y z
  obtain ⟨L₁, hL₁, hlt1⟩ :=
    exists_lt_of_csInf_lt hne1 (by linarith : chainDist x y < chainDist x y + ε / 2)
  obtain ⟨L₂, hL₂, hlt2⟩ :=
    exists_lt_of_csInf_lt hne2 (by linarith : chainDist y z < chainDist y z + ε / 2)
  exact (chainDist_le_of_hasChain (hL₁.trans hL₂)).trans (by linarith)

/-- Local coordinate of `t : Fin n → ℝ` relative to corner `a` along axis `i`. -/
@[expose] def relCoord {n : ℕ} (a : Fin n → Bool) (t : Fin n → ℝ) (i : Fin n) : ℝ :=
  if a i then 1 - t i else t i

lemma relCoord_def {n : ℕ} (a : Fin n → Bool) (t : Fin n → ℝ) (i : Fin n) :
    relCoord a t i = if a i then 1 - t i else t i := rfl

private lemma relCoord_eq_weight_ratio {n : ℕ} (φ : (Fin n → Bool) ↪ V) {t : Fin n → ℝ}
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) {a : Fin n → Bool}
    (hpos : 0 < cubeProdWeight t a) (i : Fin n) :
    cubePoint φ t (φ (PaperLib.CubicalComplex.flipCoord a i)) /
      (cubePoint φ t (φ a) + cubePoint φ t (φ (PaperLib.CubicalComplex.flipCoord a i))) =
      relCoord a t i := by
  rw [cubePoint_apply_eq, cubePoint_apply_eq]
  unfold cubeProdWeight
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hprod_eq : (∏ j ∈ Finset.univ.erase i,
      if PaperLib.CubicalComplex.flipCoord a i j then t j else 1 - t j) =
      ∏ j ∈ Finset.univ.erase i, if a j then t j else 1 - t j :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [PaperLib.CubicalComplex.flipCoord_ne a (Finset.ne_of_mem_erase hj)]
  rw [hprod_eq]
  set P := ∏ j ∈ Finset.univ.erase i, if a j then t j else 1 - t j
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ if a j then t j else 1 - t j := fun j _ ↦ by
    cases a j
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [(ht j).2]
    · simp only [↓reduceIte]; exact (ht j).1
  have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦
    finset_prod_pos_of_nonneg hnn hpos (Finset.mem_univ j)
  have hP_ne : P ≠ 0 := ne_of_gt hP_pos
  rw [PaperLib.CubicalComplex.flipCoord_self]
  cases ha : a i
  · simp only [ha, Bool.not_false, Bool.false_eq_true, ↓reduceIte, relCoord]
    have hsum : (1 - t i) * P + t i * P = P := by ring
    rw [hsum, mul_div_cancel_right₀ _ hP_ne]
  · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, relCoord]
    have hsum : t i * P + (1 - t i) * P = P := by ring
    rw [hsum, mul_div_cancel_right₀ _ hP_ne]

/-- Local coordinate of `x : CubeCompletion G` along an edge `(v, w)` (defined intrinsically from
vertex weights, with value `0` outside the open star of `v`). -/
@[expose] noncomputable def edgeCoord (v w : V) (x : CubeCompletion G) : ℝ :=
  if 0 < x.weight v then x.weight w / (x.weight v + x.weight w) else 0

lemma edgeCoord_eq_relCoord {n : ℕ} {φ : (Fin n → Bool) ↪ V} {t : Fin n → ℝ}
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) {x : CubeCompletion G} (hx : x.weight = cubePoint φ t)
    {a : Fin n → Bool} (hpos : 0 < x.weight (φ a)) (i : Fin n) :
    edgeCoord (φ a) (φ (PaperLib.CubicalComplex.flipCoord a i)) x = relCoord a t i := by
  unfold edgeCoord
  rw [ite_eq_left hpos, hx]
  have hp : 0 < cubeProdWeight t a := by rwa [hx, cubePoint_apply_eq] at hpos
  exact relCoord_eq_weight_ratio φ ht hp i

lemma edgeCoord_eq_zero_of_not_mem {n : ℕ} {φ : (Fin n → Bool) ↪ V} {t : Fin n → ℝ}
    {x : CubeCompletion G} (hx : x.weight = cubePoint φ t)
    {v w : V} (hw : w ∉ Set.range φ) : edgeCoord v w x = 0 := by
  unfold edgeCoord
  split_ifs
  · rw [hx, cubePoint_apply_of_not_mem φ t hw, zero_div]
  · rfl

lemma edgeCoord_in_cube {n : ℕ} {φ : (Fin n → Bool) ↪ V} (hφ : IsInducedCube G φ)
    {t : Fin n → ℝ} (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1)
    {x : CubeCompletion G} (hx : x.weight = cubePoint φ t)
    {a : Fin n → Bool} (hpos : 0 < x.weight (φ a)) {w : V} (hadj : G.Adj (φ a) w) :
    (∃ i : Fin n, φ (PaperLib.CubicalComplex.flipCoord a i) = w ∧
        edgeCoord (φ a) w x = relCoord a t i) ∨
      (w ∉ Set.range φ ∧ edgeCoord (φ a) w x = 0) := by
  by_cases hw : w ∈ Set.range φ
  · obtain ⟨b, rfl⟩ := hw
    obtain ⟨i, rfl⟩ := (hφ a b).1 hadj
    exact Or.inl ⟨i, rfl, edgeCoord_eq_relCoord ht hx hpos i⟩
  · exact Or.inr ⟨hw, edgeCoord_eq_zero_of_not_mem hx hw⟩

/-- Vertex height `vertexHeight v x ∈ [0, 1]`: equal to the maximum local coordinate of `x`
relative to `v` when `v ∈ x.supp`, and `1` otherwise. -/
@[expose] noncomputable def vertexHeight (v : V) (x : CubeCompletion G) : ℝ :=
  if 0 < x.weight v then
    sSup ({0} ∪ { r : ℝ | ∃ w : V, G.Adj v w ∧ r = edgeCoord v w x })
  else 1

lemma vertexHeight_eq_finset_sup {n : ℕ} {φ : (Fin n → Bool) ↪ V} (hφ : IsInducedCube G φ)
    {t : Fin n → ℝ} (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1)
    {x : CubeCompletion G} (hx : x.weight = cubePoint φ t) (a : Fin n → Bool) :
    vertexHeight (φ a) x =
      Finset.univ.fold max (0 : ℝ) (fun i : Fin n ↦ relCoord a t i) := by
  have hrel_le : ∀ i : Fin n, relCoord a t i ≤ 1 := fun i ↦ by
    unfold relCoord; cases a i <;> simp <;> linarith [(ht i).1, (ht i).2]
  have hrel_nn : ∀ i : Fin n, 0 ≤ relCoord a t i := fun i ↦ by
    unfold relCoord; cases a i <;> simp <;> linarith [(ht i).1, (ht i).2]
  have hfold_ge : ∀ i : Fin n, relCoord a t i ≤
      Finset.univ.fold max (0 : ℝ) (fun j : Fin n ↦ relCoord a t j) := fun i ↦
    (Finset.le_fold_max _).2 (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)
  have hfold_nn : (0 : ℝ) ≤ Finset.univ.fold max (0 : ℝ) (fun j : Fin n ↦ relCoord a t j) :=
    (Finset.le_fold_max _).2 (Or.inl le_rfl)
  have hfold_le : ∀ M : ℝ, 0 ≤ M → (∀ i, relCoord a t i ≤ M) →
      Finset.univ.fold max (0 : ℝ) (fun j : Fin n ↦ relCoord a t j) ≤ M := fun M hM0 hM ↦
    (Finset.fold_max_le M).2 ⟨hM0, fun i _ ↦ hM i⟩
  by_cases hpos : 0 < x.weight (φ a)
  · unfold vertexHeight; rw [ite_eq_left hpos]
    set S := {0} ∪ { r : ℝ | ∃ w : V, G.Adj (φ a) w ∧ r = edgeCoord (φ a) w x }
    have hne : S.Nonempty := ⟨0, Or.inl rfl⟩
    have hbdd : BddAbove S := ⟨1, fun r hr ↦ by
      rcases hr with rfl | ⟨w, hadj, rfl⟩
      · exact zero_le_one
      · rcases edgeCoord_in_cube hφ ht hx hpos hadj with ⟨i, _, hi⟩ | ⟨_, h0⟩
        · rw [hi]; exact hrel_le i
        · rw [h0]; exact zero_le_one⟩
    refine le_antisymm (csSup_le hne fun r hr ↦ ?_)
      (hfold_le _ (le_csSup hbdd (Or.inl rfl)) fun i ↦ ?_)
    · rcases hr with rfl | ⟨w, hadj, rfl⟩
      · exact hfold_nn
      · rcases edgeCoord_in_cube hφ ht hx hpos hadj with ⟨i, _, hi⟩ | ⟨_, h0⟩
        · rw [hi]; exact hfold_ge i
        · rw [h0]; exact hfold_nn
    · refine le_csSup hbdd (Or.inr ⟨φ (PaperLib.CubicalComplex.flipCoord a i),
        (hφ a _).2 ⟨i, rfl⟩, (edgeCoord_eq_relCoord ht hx hpos i).symm⟩)
  · unfold vertexHeight; rw [ite_eq_right hpos]
    have hnot : ¬ 0 < cubeProdWeight t a := by rwa [hx, cubePoint_apply_eq] at hpos
    rw [cubeProdWeight_pos_iff_rel ht] at hnot; push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    have hi1 : relCoord a t i = 1 := le_antisymm (hrel_le i) hi
    exact le_antisymm (hi1 ▸ hfold_ge i) (hfold_le 1 zero_le_one hrel_le)

lemma vertexHeight_eq_one_of_not_mem_supp {v : V} {x : CubeCompletion G}
    (hv : v ∉ x.supp) : vertexHeight v x = 1 := by
  unfold vertexHeight; exact ite_eq_right hv

lemma vertexHeight_lt_one_iff {v : V} {x : CubeCompletion G} :
    vertexHeight v x < 1 ↔ v ∈ x.supp := by
  obtain ⟨n, φ, t, hφ, ht, hx⟩ := x.exists_cube
  constructor
  · intro hlt; by_contra hnot; rw [vertexHeight_eq_one_of_not_mem_supp hnot] at hlt; linarith
  · intro hmem
    have hpos_v : 0 < x.weight v := hmem
    have hrange : v ∈ Set.range φ := by
      by_contra hnot; exact (ne_of_gt hpos_v) (by rw [hx, cubePoint_apply_of_not_mem _ _ hnot])
    obtain ⟨a, rfl⟩ := hrange
    rw [vertexHeight_eq_finset_sup hφ ht hx a]
    have hpos : 0 < cubeProdWeight t a := by rwa [hx, cubePoint_apply_eq] at hpos_v
    have hlt := (cubeProdWeight_pos_iff_rel ht a).1 hpos
    exact (Finset.fold_max_lt 1).2 ⟨zero_lt_one, fun i _ ↦ hlt i⟩

@[simp] lemma vertexHeight_self (v : V) : vertexHeight v (vertex (G := G) v) = 0 := by
  obtain ⟨n, φ, t, hφ, ht, hx⟩ := (vertex (G := G) v).exists_cube
  have hmem : v ∈ Set.range φ := by
    by_contra hnot
    have h0 : (vertex (G := G) v).weight v = 0 := by rw [hx, cubePoint_apply_of_not_mem _ _ hnot]
    rw [vertex_weight_self] at h0; norm_num at h0
  obtain ⟨a, rfl⟩ := hmem
  rw [vertexHeight_eq_finset_sup hφ ht hx a]
  refine le_antisymm ((Finset.fold_max_le 0).2 ⟨le_rfl, fun i _ ↦ ?_⟩)
    ((Finset.le_fold_max _).2 (Or.inl le_rfl))
  have hpos : 0 < (vertex (G := G) (φ a)).weight (φ a) := by rw [vertex_weight_self]; norm_num
  rw [← edgeCoord_eq_relCoord ht hx hpos i]
  have hne : φ a ≠ φ (PaperLib.CubicalComplex.flipCoord a i) := fun h ↦ by
    have := congrFun (φ.injective h) i; simp at this
  simp [edgeCoord, vertex_weight_of_ne hne]

lemma abs_relCoord_sub_le {n : ℕ} (a : Fin n → Bool) (tx ty : Fin n → ℝ) (i : Fin n) :
    |relCoord a tx i - relCoord a ty i| = |tx i - ty i| := by
  unfold relCoord; cases a i
  · simp
  · simp only [↓reduceIte]; rw [show 1 - tx i - (1 - ty i) = -(tx i - ty i) by ring, abs_neg]

lemma abs_coord_le_sqrt_sum {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    |f i| ≤ Real.sqrt (∑ j : Fin n, f j ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (f j)) (Finset.mem_univ i))

lemma abs_vertexHeight_sub_le_of_cubeStep (v : V) {x y : CubeCompletion G} {r : ℝ}
    (h : CubeStep x y r) : |vertexHeight v x - vertexHeight v y| ≤ r := by
  obtain ⟨n, φ, tx, ty, hφ, htx, hty, hx, hy, rfl⟩ := h
  by_cases hv : v ∈ Set.range φ
  · obtain ⟨a, rfl⟩ := hv
    rw [vertexHeight_eq_finset_sup hφ htx hx a, vertexHeight_eq_finset_sup hφ hty hy a]
    set M := Real.sqrt (∑ i : Fin n, (tx i - ty i) ^ 2)
    have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
    have h1 : Finset.univ.fold max (0 : ℝ) (fun i ↦ relCoord a tx i) ≤
        Finset.univ.fold max (0 : ℝ) (fun i ↦ relCoord a ty i) + M := by
      refine (Finset.fold_max_le _).2
        ⟨add_nonneg ((Finset.le_fold_max _).2 (Or.inl le_rfl)) hM_nn, fun i _ ↦ ?_⟩
      have hdiff : |relCoord a tx i - relCoord a ty i| ≤ M :=
        (abs_relCoord_sub_le a tx ty i).le.trans (abs_coord_le_sqrt_sum (fun j ↦ tx j - ty j) i)
      have hle : relCoord a ty i ≤ Finset.univ.fold max (0 : ℝ) (fun j ↦ relCoord a ty j) :=
        (Finset.le_fold_max _).2 (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)
      linarith [(abs_le.1 hdiff).2]
    have h2 : Finset.univ.fold max (0 : ℝ) (fun i ↦ relCoord a ty i) ≤
        Finset.univ.fold max (0 : ℝ) (fun i ↦ relCoord a tx i) + M := by
      refine (Finset.fold_max_le _).2
        ⟨add_nonneg ((Finset.le_fold_max _).2 (Or.inl le_rfl)) hM_nn, fun i _ ↦ ?_⟩
      have hdiff : |relCoord a tx i - relCoord a ty i| ≤ M :=
        (abs_relCoord_sub_le a tx ty i).le.trans (abs_coord_le_sqrt_sum (fun j ↦ tx j - ty j) i)
      have hle : relCoord a tx i ≤ Finset.univ.fold max (0 : ℝ) (fun j ↦ relCoord a tx j) :=
        (Finset.le_fold_max _).2 (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)
      linarith [(abs_le.1 hdiff).1]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have hnx : v ∉ x.supp := fun hpos ↦ by
      rw [mem_supp_iff, hx, cubePoint_apply_of_not_mem _ _ hv] at hpos; linarith
    have hny : v ∉ y.supp := fun hpos ↦ by
      rw [mem_supp_iff, hy, cubePoint_apply_of_not_mem _ _ hv] at hpos; linarith
    rw [vertexHeight_eq_one_of_not_mem_supp hnx, vertexHeight_eq_one_of_not_mem_supp hny,
      sub_self, abs_zero]
    exact Real.sqrt_nonneg _

/-- `vertexHeight v` is globally $1$-Lipschitz on `CubeCompletion G`. -/
theorem abs_vertexHeight_sub_le_chainDist (hconn : G.Connected) (v : V)
    (x y : CubeCompletion G) : |vertexHeight v x - vertexHeight v y| ≤ chainDist x y := by
  have hchain : ∀ {a b : CubeCompletion G} {L : ℝ}, HasChain a b L →
      |vertexHeight v a - vertexHeight v b| ≤ L := by
    intro a b L hc; induction hc with
    | refl _ => simp
    | cons hs _ ih =>
      calc |vertexHeight v _ - vertexHeight v _|
          ≤ |vertexHeight v _ - vertexHeight v _| + |vertexHeight v _ - vertexHeight v _| :=
            abs_sub_le _ _ _
        _ ≤ _ + _ := add_le_add (abs_vertexHeight_sub_le_of_cubeStep v hs) ih
  exact le_csInf (exists_hasChain_of_connected hconn x y) fun _ h ↦ hchain h

/-- Along any cube-chain starting at `x` whose total length `L` satisfies
`vertexHeight v x + L < 1`, every edge coordinate `edgeCoord v w` is $1$-Lipschitz. -/
theorem abs_edgeCoord_sub_le_of_hasChain {v w : V} (hadj : G.Adj v w)
    {x y : CubeCompletion G} {L : ℝ} (hc : HasChain x y L) (hlt : vertexHeight v x + L < 1) :
    |edgeCoord v w x - edgeCoord v w y| ≤ L := by
  induction hc with
  | refl _ => simp
  | @cons a b z r L' hstep hrest ih =>
    have hr_nn := cubeStep_nonneg hstep
    have hL'_nn := hrest.nonneg
    have hha : vertexHeight v a < 1 := by linarith
    have hhb : vertexHeight v b < 1 := by
      have := abs_vertexHeight_sub_le_of_cubeStep v hstep
      linarith [(abs_le.1 this).1]
    have hva : v ∈ a.supp := vertexHeight_lt_one_iff.1 hha
    have hvb : v ∈ b.supp := vertexHeight_lt_one_iff.1 hhb
    have hstep_le : |edgeCoord v w a - edgeCoord v w b| ≤ r := by
      obtain ⟨n, φ, ta, tb, hφ, hta, htb, ha, hb, rfl⟩ := hstep
      have hv_range : v ∈ Set.range φ := by
        by_contra hnot
        have : a.weight v = 0 := by rw [ha, cubePoint_apply_of_not_mem _ _ hnot]
        exact (ne_of_gt hva) this
      obtain ⟨c, rfl⟩ := hv_range
      rcases edgeCoord_in_cube hφ hta ha hva hadj with ⟨i, hiw, hca⟩ | ⟨hnot, hca⟩
      · have hcb : edgeCoord (φ c) w b = relCoord c tb i := by
          rw [← hiw]; exact edgeCoord_eq_relCoord htb hb hvb i
        rw [hca, hcb, abs_relCoord_sub_le]
        exact abs_coord_le_sqrt_sum (fun j ↦ ta j - tb j) i
      · rw [hca, edgeCoord_eq_zero_of_not_mem hb hnot, sub_self, abs_zero]
        exact Real.sqrt_nonneg _
    have hih := ih (by
      have := abs_vertexHeight_sub_le_of_cubeStep v hstep
      linarith [(abs_le.1 this).1])
    exact (abs_sub_le _ _ _).trans (add_le_add hstep_le hih)

/-- Every point `x : CubeCompletion G` admits a minimal induced cube whose image is `x.supp`. -/
theorem exists_minimal_cube (x : CubeCompletion G) :
    ∃ (n : ℕ) (φ : (Fin n → Bool) ↪ V) (t : Fin n → ℝ),
      IsInducedCube G φ ∧ (∀ i, t i ∈ Ioo (0 : ℝ) 1) ∧
      x.weight = cubePoint φ t ∧ Set.range φ = x.supp := by
  obtain ⟨m, ψ, s, hψ, hs, hx⟩ := x.exists_cube
  let F : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 < s i ∧ s i < 1
  let e : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let lift : (Fin F.card → Bool) → (Fin m → Bool) := fun a j ↦
    if hj : j ∈ F then a (e.symm ⟨j, hj⟩) else decide (s j = 1)
  have hlift_inj : Function.Injective lift := fun a b hab ↦ funext fun i ↦ by
    have := congrFun hab (e i).val
    simp only [lift, (e i).property, ↓reduceDIte] at this
    simpa only [Subtype.coe_eta, Equiv.symm_apply_apply] using this
  let φ : (Fin F.card → Bool) ↪ V := ⟨fun a ↦ ψ (lift a), ψ.injective.comp hlift_inj⟩
  let t : Fin F.card → ℝ := fun i ↦ s (e i).val
  have ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1 := fun i ↦ (Finset.mem_filter.1 (e i).property).2
  have hφ : IsInducedCube G φ := fun a b ↦ by
    rw [show φ a = ψ (lift a) from rfl, show φ b = ψ (lift b) from rfl, hψ]
    constructor
    · rintro ⟨j, hj⟩
      by_cases hjF : j ∈ F
      · refine ⟨e.symm ⟨j, hjF⟩, funext fun i ↦ ?_⟩
        have := congrFun hj (e i).val
        by_cases hi : i = e.symm ⟨j, hjF⟩
        · subst hi
          simp only [Equiv.apply_symm_apply, PaperLib.CubicalComplex.flipCoord_self] at this ⊢
          simpa [lift, hjF] using this
        · have hne : (e i).val ≠ j := fun h ↦
            hi ((e.eq_symm_apply).2 (Subtype.ext h))
          rw [PaperLib.CubicalComplex.flipCoord_ne _ hne] at this
          rw [PaperLib.CubicalComplex.flipCoord_ne _ hi]
          simpa [lift, (e i).property] using this
      · exfalso
        have := congrFun hj j
        simp [lift, hjF] at this
    · rintro ⟨i, rfl⟩
      refine ⟨(e i).val, funext fun j ↦ ?_⟩
      by_cases hj : j = (e i).val
      · subst hj; simp [lift, (e i).property]
      · rw [PaperLib.CubicalComplex.flipCoord_ne _ hj]
        by_cases hjF : j ∈ F
        · have hne : e.symm ⟨j, hjF⟩ ≠ i := fun h ↦ hj (by rw [← h]; simp)
          simp [lift, hjF, PaperLib.CubicalComplex.flipCoord_ne _ hne]
        · simp [lift, hjF]
  have hwt : ∀ a : Fin F.card → Bool, cubeProdWeight t a = cubeProdWeight s (lift a) := fun a ↦ by
    unfold cubeProdWeight
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j ↦ j ∈ F)]
    have houtside : (∏ j ∈ Finset.univ.filter (fun j ↦ ¬ j ∈ F),
        if lift a j then s j else 1 - s j) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hjnot : j ∉ F := (Finset.mem_filter.1 hj).2
      have h01 : s j = 0 ∨ s j = 1 := by
        have hmem := hs j
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hjnot
        rcases hjnot with hle | hge <;> [exact Or.inl (le_antisymm hle hmem.1);
          exact Or.inr (le_antisymm hmem.2 hge)]
      rcases h01 with h0 | h1
      · simp [lift, hjnot, h0]
      · simp [lift, hjnot, h1]
    rw [houtside, mul_one]
    have hsub : ∏ x ∈ Finset.univ.filter (fun j ↦ j ∈ F),
          (if lift a x = true then s x else 1 - s x) =
        ∏ x : F, (if lift a x.val = true then s x.val else 1 - s x.val) := by
      have hfeq : Finset.univ.filter (fun j ↦ j ∈ F) = F := by ext j; simp
      rw [hfeq]
      exact Finset.prod_subtype F (fun _ ↦ Iff.rfl)
        (fun x ↦ if lift a x = true then s x else 1 - s x)
    rw [hsub]
    refine Fintype.prod_equiv e _ _ fun i ↦ ?_
    simp [lift, t, (e i).property]
  have hrange : Set.range φ = x.supp := by
    ext v; simp only [mem_range, mem_supp_iff, hx]
    constructor
    · rintro ⟨a, rfl⟩
      change 0 < cubePoint ψ s (ψ (lift a))
      rw [cubePoint_apply_eq, ← hwt a]
      exact (cubeProdWeight_pos_iff (fun i ↦ Ioo_subset_Icc_self (ht i)) a).2 fun i ↦
        ⟨fun h0 ↦ absurd h0 (ne_of_gt (ht i).1), fun h1 ↦ absurd h1 (ne_of_lt (ht i).2)⟩
    · intro hpos
      have hv_range : v ∈ Set.range ψ := by
        by_contra hnot; rw [cubePoint_apply_of_not_mem _ _ hnot] at hpos; linarith
      obtain ⟨c, rfl⟩ := hv_range
      rw [cubePoint_apply_eq] at hpos
      have hc := (cubeProdWeight_pos_iff hs c).1 hpos
      refine ⟨fun i ↦ c (e i).val, congrArg ψ (funext fun j ↦ ?_)⟩
      by_cases hjF : j ∈ F
      · simp [lift, hjF]
      · simp only [lift, hjF, ↓reduceDIte]
        have h01 : s j = 0 ∨ s j = 1 := by
          have hmem := hs j
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hjF
          rcases hjF with hle | hge <;> [exact Or.inl (le_antisymm hle hmem.1);
            exact Or.inr (le_antisymm hmem.2 hge)]
        rcases h01 with h0 | h1
        · simp [h0, (hc j).1 h0]
        · simp [h1, (hc j).2 h1]
  have hx' : x.weight = cubePoint φ t := by
    ext v
    by_cases hv : v ∈ Set.range φ
    · obtain ⟨a, rfl⟩ := hv
      rw [hx, cubePoint_apply_eq, show φ a = ψ (lift a) from rfl, cubePoint_apply_eq, hwt a]
    · rw [cubePoint_apply_of_not_mem _ _ hv]
      have hnot : v ∉ x.supp := by rwa [← hrange]
      have hnn : 0 ≤ x.weight v := by
        rw [hx]
        by_cases hvm : v ∈ Set.range ψ
        · obtain ⟨c, rfl⟩ := hvm; rw [cubePoint_apply_eq]; exact cubeProdWeight_nonneg hs c
        · rw [cubePoint_apply_of_not_mem _ _ hvm]
      exact le_antisymm (not_lt.1 hnot) hnn
  exact ⟨F.card, φ, t, hφ, ht, hx', hrange⟩

lemma eq_of_chainDist_eq_zero (hconn : G.Connected) {x y : CubeCompletion G}
    (h0 : chainDist x y = 0) : x = y := by
  have hsupp : x.supp = y.supp := by
    ext v
    have hvh : vertexHeight v x = vertexHeight v y := by
      have h := abs_vertexHeight_sub_le_chainDist hconn v x y
      rw [h0] at h; linarith [abs_nonpos_iff.1 h]
    rw [← vertexHeight_lt_one_iff, ← vertexHeight_lt_one_iff, hvh]
  obtain ⟨n, φ, tx, hφ, _, hx, hrange⟩ := exists_minimal_cube x
  obtain ⟨m, ψ, ty, _, _, hy, hrange_y⟩ := exists_minimal_cube y
  have hratio : ∀ (a : Fin n → Bool) (i : Fin n),
      edgeCoord (φ a) (φ (PaperLib.CubicalComplex.flipCoord a i)) x =
        edgeCoord (φ a) (φ (PaperLib.CubicalComplex.flipCoord a i)) y := by
    intro a i
    have hva : φ a ∈ x.supp := hrange ▸ ⟨a, rfl⟩
    have hlt : vertexHeight (φ a) x < 1 := vertexHeight_lt_one_iff.2 hva
    have hadj : G.Adj (φ a) (φ (PaperLib.CubicalComplex.flipCoord a i)) := (hφ a _).2 ⟨i, rfl⟩
    refine sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg _)))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    set δ := min ε ((1 - vertexHeight (φ a) x) / 2)
    have hδ_pos : 0 < δ := lt_min hε (by linarith)
    have hne_ch : {L | HasChain x y L}.Nonempty := exists_hasChain_of_connected hconn x y
    obtain ⟨L, hL, hLlt⟩ := exists_lt_of_csInf_lt hne_ch
      (by rw [h0]; exact hδ_pos : chainDist x y < δ)
    have hL_lt1 : vertexHeight (φ a) x + L < 1 := by
      have : δ ≤ (1 - vertexHeight (φ a) x) / 2 := min_le_right _ _
      linarith
    have hle := abs_edgeCoord_sub_le_of_hasChain hadj hL hL_lt1
    have hδ_le : δ ≤ ε := min_le_left _ _
    linarith
  have hprop_step : ∀ (a : Fin n → Bool) (i : Fin n),
      y.weight (φ (PaperLib.CubicalComplex.flipCoord a i)) * x.weight (φ a) =
        x.weight (φ (PaperLib.CubicalComplex.flipCoord a i)) * y.weight (φ a) := by
    intro a i
    have hxa : 0 < x.weight (φ a) := mem_supp_iff.1 (hrange ▸ ⟨a, rfl⟩)
    have hya : 0 < y.weight (φ a) := mem_supp_iff.1 (hsupp ▸ (hrange ▸ ⟨a, rfl⟩))
    have hxb : 0 < x.weight (φ (PaperLib.CubicalComplex.flipCoord a i)) :=
      mem_supp_iff.1 (hrange ▸ ⟨_, rfl⟩)
    have hyb : 0 < y.weight (φ (PaperLib.CubicalComplex.flipCoord a i)) :=
      mem_supp_iff.1 (hsupp ▸ (hrange ▸ ⟨_, rfl⟩))
    have heq := hratio a i
    unfold edgeCoord at heq
    rw [ite_eq_left hxa, ite_eq_left hya] at heq
    have hd1 : x.weight (φ a) + x.weight (φ (PaperLib.CubicalComplex.flipCoord a i)) ≠ 0 := by
      linarith
    have hd2 : y.weight (φ a) + y.weight (φ (PaperLib.CubicalComplex.flipCoord a i)) ≠ 0 := by
      linarith
    rw [div_eq_div_iff hd1 hd2] at heq
    linarith
  let a₀ : Fin n → Bool := fun _ ↦ false
  have hprop : ∀ a : Fin n → Bool,
      y.weight (φ a) * x.weight (φ a₀) = x.weight (φ a) * y.weight (φ a₀) := by
    have hind : ∀ k : ℕ, ∀ a : Fin n → Bool,
        (Finset.univ.filter fun i ↦ a i ≠ a₀ i).card = k →
        y.weight (φ a) * x.weight (φ a₀) = x.weight (φ a) * y.weight (φ a₀) := by
      intro k; induction k with
      | zero =>
        intro a hk
        have ha : a = a₀ := funext fun i ↦ by
          by_contra hne
          have hmem : i ∈ Finset.univ.filter fun i ↦ a i ≠ a₀ i := by simp [hne]
          have := Finset.card_pos.2 ⟨i, hmem⟩; omega
        rw [ha]; ring
      | succ k ih =>
        intro a hk
        obtain ⟨i, hi⟩ := Finset.card_pos.1
          (by omega : 0 < (Finset.univ.filter fun i ↦ a i ≠ a₀ i).card)
        have hne : a i ≠ a₀ i := (Finset.mem_filter.1 hi).2
        let b := PaperLib.CubicalComplex.flipCoord a i
        have hcard : (Finset.univ.filter fun j ↦ b j ≠ a₀ j).card = k := by
          have heq : (Finset.univ.filter fun j ↦ b j ≠ a₀ j) =
              (Finset.univ.filter fun j ↦ a j ≠ a₀ j).erase i := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, b]
            by_cases hji : j = i
            · subst hji; simp only [PaperLib.CubicalComplex.flipCoord_self]
              cases ha : a j <;> cases h0 : a₀ j <;> simp_all
            · simp [hji]
          rw [heq, Finset.card_erase_of_mem hi, hk]; omega
        have hih := ih b hcard
        have hstep := hprop_step b i
        rw [PaperLib.CubicalComplex.flipCoord_flipCoord] at hstep
        have hxb : x.weight (φ b) ≠ 0 := ne_of_gt (mem_supp_iff.1 (hrange ▸ ⟨b, rfl⟩))
        have : (y.weight (φ a) * x.weight (φ a₀) - x.weight (φ a) * y.weight (φ a₀)) *
            x.weight (φ b) = 0 := by
          linear_combination x.weight (φ a₀) * hstep + x.weight (φ a) * hih
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hxb)
    intro a; exact hind _ a rfl
  have hsum_x : ∑ a : Fin n → Bool, x.weight (φ a) = 1 := by
    simp_rw [hx, cubePoint_apply_eq]; exact sum_cubeProdWeight tx
  have hsum_y : ∑ a : Fin n → Bool, y.weight (φ a) = 1 := by
    have heq_img : Set.range φ = Set.range ψ := hrange.trans (hsupp.trans hrange_y.symm)
    have hmemψ : ∀ a : Fin n → Bool, φ a ∈ Set.range ψ :=
      fun a ↦ heq_img ▸ ⟨a, rfl⟩
    let e : (Fin n → Bool) ≃ (Fin m → Bool) :=
      Equiv.ofBijective
        (fun a ↦ (hmemψ a).choose)
        ⟨fun a₁ a₂ h ↦ φ.injective (by
            have h1 := (hmemψ a₁).choose_spec
            have h2 := (hmemψ a₂).choose_spec
            dsimp only at h; rw [h] at h1; exact h1.symm.trans h2),
         fun b ↦ by
            have hb : ψ b ∈ Set.range φ := heq_img.symm ▸ ⟨b, rfl⟩
            obtain ⟨a, ha⟩ := hb
            exact ⟨a, ψ.injective ((hmemψ a).choose_spec.trans ha)⟩⟩
    have hφe : ∀ a, φ a = ψ (e a) := fun a ↦ (hmemψ a).choose_spec.symm
    simp_rw [hφe, hy, cubePoint_apply_eq]
    rw [Fintype.sum_equiv e _ (fun b ↦ cubeProdWeight ty b) (fun _ ↦ rfl)]
    exact sum_cubeProdWeight ty
  have hratio0 : x.weight (φ a₀) = y.weight (φ a₀) := by
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun a _ ↦ hprop a
    rw [← Finset.sum_mul, ← Finset.sum_mul, hsum_y, hsum_x, one_mul, one_mul] at hsum
    exact hsum
  have hxa0_ne : x.weight (φ a₀) ≠ 0 := ne_of_gt (mem_supp_iff.1 (hrange ▸ ⟨a₀, rfl⟩))
  ext v
  by_cases hv : v ∈ Set.range φ
  · obtain ⟨a, rfl⟩ := hv
    have hp := hprop a
    rw [← hratio0] at hp
    exact (mul_right_cancel₀ hxa0_ne hp).symm
  · have hx0 : x.weight v = 0 := by rw [hx, cubePoint_apply_of_not_mem _ _ hv]
    have hy0 : y.weight v = 0 := by
      rw [hy, cubePoint_apply_of_not_mem _ _ (by rwa [hrange_y, ← hsupp, ← hrange])]
    rw [hx0, hy0]

end CubeCompletion

/-- The canonical cube-chain `MetricSpace` on `CubeCompletion G` for any connected simple graph `G`.
-/
@[expose, instance_reducible] noncomputable def cubeCompletionMetricSpace (hconn : G.Connected) :
    MetricSpace (CubeCompletion G) where
  dist := CubeCompletion.chainDist
  dist_self := CubeCompletion.chainDist_self
  dist_comm := CubeCompletion.chainDist_comm
  dist_triangle := CubeCompletion.chainDist_triangle hconn
  eq_of_dist_eq_zero := CubeCompletion.eq_of_chainDist_eq_zero hconn

end GraphCubeCompletion

end PaperLib.SimpleGraph
