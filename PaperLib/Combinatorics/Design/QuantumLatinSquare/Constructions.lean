module

public import PaperLib.Combinatorics.Design.QuantumLatinSquare.Basic
public import PaperLib.Combinatorics.LatinSquare.Basic

/-!
# Quantum Latin Squares: Constructions and Hadamard-Pair Bases

Systematic constructions of quantum Latin squares (QLSs) and orthonormal bases in complex Euclidean
space: embedding classical Latin squares into `PaperLib.QuantumLatinSquare n` as the
minimal-cardinality locus `card = n`, coordinate-plane Hadamard pairs (`PaperLib.hadamardPlus` and
`PaperLib.hadamardMinus`) with full coordinate, inner-product, and global-phase separation
properties, disjoint-support and block orthonormality criteria, and iterated `2 × 2` Hadamard
rotations on orthonormal quadruples.

## Main definitions

- `PaperLib.QuantumLatinSquare.ofClassical`: embedding of classical Latin squares
  `LatinSquare (Fin n)` into `PaperLib.QuantumLatinSquare n` via the computational basis.
- `PaperLib.hadamardPlus`, `PaperLib.hadamardMinus`: coordinate-plane Hadamard pairs in
  `EuclideanSpace ℂ (Fin n)`.

## Main results

- `PaperLib.QuantumLatinSquare.ofClassical_def`, `PaperLib.QuantumLatinSquare.ofClassical_apply`,
  `PaperLib.QuantumLatinSquare.card_ofClassical`: definitional unfolding, entry evaluation, and
  proof that the QLS cardinality of an embedded classical Latin square equals `n`.
- `PaperLib.hadamardPlus_def`, `PaperLib.hadamardMinus_def`, `PaperLib.hadamardPlus_apply`,
  `PaperLib.hadamardMinus_apply`, `PaperLib.hadamardPlus_apply_left`,
  `PaperLib.hadamardPlus_apply_right`, `PaperLib.hadamardPlus_apply_of_ne`,
  `PaperLib.hadamardMinus_apply_left`, `PaperLib.hadamardMinus_apply_right`,
  `PaperLib.hadamardMinus_apply_of_ne`, `PaperLib.norm_hadamardPlus`, `PaperLib.norm_hadamardMinus`,
  `PaperLib.inner_hadamardPlus_hadamardMinus`, `PaperLib.inner_hadamardMinus_hadamardPlus`:
  coordinate, norm, and orthogonality identities for coordinate-plane Hadamard pairs.
- `PaperLib.not_phaseEquiv_hadamardPlus_hadamardMinus`,
  `PaperLib.not_phaseEquiv_hadamardMinus_hadamardPlus`,
  `PaperLib.not_phaseEquiv_hadamardPlus_single`, `PaperLib.not_phaseEquiv_single_hadamardPlus`,
  `PaperLib.not_phaseEquiv_hadamardMinus_single`, `PaperLib.not_phaseEquiv_single_hadamardMinus`,
  `PaperLib.not_phaseEquiv_hadamardPlus_hadamardPlus`,
  `PaperLib.not_phaseEquiv_hadamardPlus_hadamardMinus_of_ne`,
  `PaperLib.not_phaseEquiv_hadamardMinus_hadamardPlus_of_ne`,
  `PaperLib.not_phaseEquiv_hadamardMinus_hadamardMinus`: complete global-phase separation among
  coordinate-plane Hadamard pairs and computational basis vectors.
- `PaperLib.inner_eq_zero_of_disjoint_support`, `PaperLib.orthonormal_of_disjoint_blocks`,
  `PaperLib.orthonormal_hadamardPair`, `PaperLib.orthonormal_iteratedHadamard4`: disjoint-support
  orthogonality, block-partition orthonormality, and iterated `2 × 2` Hadamard orthonormal bases.

## References

- B. Musto and J. Vicary, *Quantum Latin squares and unitary error bases*,
  Quantum Inf. Comput. 16 (2016), no. 15–16, 1318–1332, `doi:10.26421/qic16.15-16-4`.
- B. Musto, *Constructing mutually unbiased bases from quantum Latin squares*,
  Electron. Proc. Theor. Comput. Sci. 236 (2017), 108–126, `doi:10.4204/eptcs.236.8`.
- D. Goyeneche, Z. Raissi, S. Di Martino, and K. Życzkowski,
  *Entanglement and quantum combinatorial designs*,
  Phys. Rev. A 97 (2018), 062326, `doi:10.1103/physreva.97.062326`.
- I. Nechita and J. Pillet, *SudoQ -- a quantum variant of the popular game*,
  Quantum Inf. Comput. 21 (2021), no. 9–10, 781–799, `doi:10.26421/qic21.9-10-4`.
- J. Dénes and A. D. Keedwell, *Latin Squares and their Applications*, 2nd ed.,
  Academic Press, 2015, `doi:10.1016/c2014-0-03412-0`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed.,
  Cambridge University Press, 2012, `doi:10.1017/cbo9781139020411`.
* Zhipeng Xu, *Three Quantum Latin Squares of Order 6 with Cardinalities 13, 15, and 17*,
  arXiv:2605.15540 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### Classical Latin square embedding -/

namespace QuantumLatinSquare

/-- Embed a classical Latin square `L : LatinSquare (Fin n)` into `QuantumLatinSquare n` by
sending `(i, j)` to the computational basis vector `EuclideanSpace.single (L i j) (1 : ℂ)`. -/
noncomputable def ofClassical {n : ℕ} (L : LatinSquare (Fin n)) : QuantumLatinSquare n :=
  ofOrthonormal (fun i j : Fin n ↦ EuclideanSpace.single (L i j) (1 : ℂ))
    (fun i ↦ (EuclideanSpace.orthonormal_single (ι := Fin n) (𝕜 := ℂ)).comp
      (L i) (L.row_injective i))
    (fun j ↦ (EuclideanSpace.orthonormal_single (ι := Fin n) (𝕜 := ℂ)).comp
      (fun i ↦ L i j) (L.col_injective j))

/-- Definitional unfolding of `QuantumLatinSquare.ofClassical`. -/
lemma ofClassical_def {n : ℕ} (L : LatinSquare (Fin n)) :
    ofClassical L =
      ofOrthonormal (fun i j : Fin n ↦ EuclideanSpace.single (L i j) (1 : ℂ))
        (fun i ↦ (EuclideanSpace.orthonormal_single (ι := Fin n) (𝕜 := ℂ)).comp
          (L i) (L.row_injective i))
        (fun j ↦ (EuclideanSpace.orthonormal_single (ι := Fin n) (𝕜 := ℂ)).comp
          (fun i ↦ L i j) (L.col_injective j)) := by
  rfl

/-- Evaluating `QuantumLatinSquare.ofClassical L` at `(i, j)` returns the computational basis
vector `EuclideanSpace.single (L i j) (1 : ℂ)`. -/
@[simp, grind =]
lemma ofClassical_apply {n : ℕ} (L : LatinSquare (Fin n)) (i j : Fin n) :
    ofClassical L i j = EuclideanSpace.single (L i j) (1 : ℂ) := by
  exact ofOrthonormal_apply _ _ _ i j

/-- The quantum Latin square embedded from a classical Latin square of order `n` has cardinality
`n`. -/
theorem card_ofClassical {n : ℕ} (L : LatinSquare (Fin n)) :
    (ofClassical L).card = n := by
  classical
  refine le_antisymm ?_ (le_card _)
  let qmk := Quotient.mk (phaseSetoid (EuclideanSpace ℂ (Fin n)))
  have hsub : (ofClassical L).phaseClasses ⊆
      (Finset.univ : Finset (Fin n)).image (fun k ↦ qmk (EuclideanSpace.single k (1 : ℂ))) := by
    intro q hq
    obtain ⟨i, j, rfl⟩ := ((ofClassical L).mem_phaseClasses_iff q).mp hq
    exact Finset.mem_image.mpr
      ⟨L i j, Finset.mem_univ _, congrArg qmk (ofClassical_apply L i j).symm⟩
  calc
    (ofClassical L).card = (ofClassical L).phaseClasses.card := card_def _
    _ ≤ ((Finset.univ : Finset (Fin n)).image
        (fun k ↦ qmk (EuclideanSpace.single k (1 : ℂ)))).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := Finset.card_fin n

end QuantumLatinSquare

/-! ### Support-disjointness and iterated Hadamard orthonormal bases -/

section BlockAndHadamardBases

private lemma inner_symm_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y : E} (h : inner ℂ x y = 0) : inner ℂ y x = 0 := by
  rw [← inner_conj_symm, h, map_zero]

private lemma inner_hadamardPlus_eq_zero_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x a b : E} (ha : inner ℂ x a = 0) (hb : inner ℂ x b = 0) :
    inner ℂ x (((1 / Real.sqrt 2 : ℝ) : ℂ) • (a + b)) = 0 := by
  simp only [inner_smul_right, inner_add_right, ha, hb, add_zero, mul_zero]

private lemma inner_hadamardMinus_eq_zero_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x a b : E} (ha : inner ℂ x a = 0) (hb : inner ℂ x b = 0) :
    inner ℂ x (((1 / Real.sqrt 2 : ℝ) : ℂ) • (a - b)) = 0 := by
  simp only [inner_smul_right, inner_sub_right, ha, hb, sub_zero, mul_zero]

/-- Two vectors in `EuclideanSpace ℂ (Fin n)` with disjoint coordinate supports are orthogonal. -/
theorem inner_eq_zero_of_disjoint_support {n : ℕ} {u v : EuclideanSpace ℂ (Fin n)}
    (h : ∀ k, u k = 0 ∨ v k = 0) : inner ℂ u v = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases h k with hk | hk <;> simp [hk]

/-- A family of unit vectors in `EuclideanSpace ℂ (Fin n)` supported on blocks `block a` is
orthonormal whenever every pair of distinct indices has either disjoint support blocks or vanishing
inner product. -/
theorem orthonormal_of_disjoint_blocks {n : ℕ} {v : Fin n → EuclideanSpace ℂ (Fin n)}
    (block : Fin n → Finset (Fin n)) (hsupp : ∀ a k, k ∉ block a → v a k = 0)
    (hpair : ∀ a b, a ≠ b → Disjoint (block a) (block b) ∨ inner ℂ (v a) (v b) = 0)
    (hnorm : ∀ a, ‖v a‖ = 1) : Orthonormal ℂ v := by
  rw [orthonormal_iff_ite]
  intro a b
  split_ifs with hab
  · subst hab
    exact inner_self_eq_one_of_norm_eq_one (hnorm a)
  · rcases hpair a b hab with hdisj | hinner
    · refine inner_eq_zero_of_disjoint_support fun k ↦ ?_
      by_cases hk : k ∈ block a
      · exact Or.inr (hsupp b k (Finset.disjoint_left.mp hdisj hk))
      · exact Or.inl (hsupp a k hk)
    · exact hinner

private lemma forall_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨_ + 2, _⟩ => by omega

private lemma inner_hadamard_combo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℂ u v = 0) (s₁ s₂ : ℝ) :
    inner ℂ (((1 / Real.sqrt 2 : ℝ) : ℂ) • (u + (s₁ : ℂ) • v))
      (((1 / Real.sqrt 2 : ℝ) : ℂ) • (u + (s₂ : ℂ) • v)) =
      (((1 + s₁ * s₂) / 2 : ℝ) : ℂ) := by
  have huu : inner ℂ u u = 1 := inner_self_eq_one_of_norm_eq_one hu
  have hvv : inner ℂ v v = 1 := inner_self_eq_one_of_norm_eq_one hv
  have hvu : inner ℂ v u = 0 := inner_symm_eq_zero huv
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    Complex.conj_ofReal, huu, hvv, huv, hvu]
  push_cast
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  field_simp
  rw [h2]
  ring

/-- Applying the `2 × 2` Walsh--Hadamard rotation to any orthonormal pair `(u, v)` yields an
orthonormal pair `((u + v) / √2, (u - v) / √2)`. -/
theorem orthonormal_hadamardPair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℂ u v = 0) :
    Orthonormal ℂ
      ![((1 / Real.sqrt 2 : ℝ) : ℂ) • (u + v), ((1 / Real.sqrt 2 : ℝ) : ℂ) • (u - v)] := by
  rw [orthonormal_iff_ite]
  have hp : ((1 / Real.sqrt 2 : ℝ) : ℂ) • (u + v) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (u + ((1 : ℝ) : ℂ) • v) := by simp
  have hm : ((1 / Real.sqrt 2 : ℝ) : ℂ) • (u - v) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (u + ((-1 : ℝ) : ℂ) • v) := by
    simp [sub_eq_add_neg]
  rw [hp, hm]
  refine forall_fin_two ?_ ?_ <;> refine forall_fin_two ?_ ?_ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_hadamard_combo hu hv huv] <;>
    norm_num

private lemma forall_fin_four {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨_ + 4, _⟩ => by omega

private lemma orthonormal_four {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x₀ x₁ x₂ x₃ : E}
    (h0 : ‖x₀‖ = 1) (h1 : ‖x₁‖ = 1) (h2 : ‖x₂‖ = 1) (h3 : ‖x₃‖ = 1)
    (h01 : inner ℂ x₀ x₁ = 0) (h02 : inner ℂ x₀ x₂ = 0) (h03 : inner ℂ x₀ x₃ = 0)
    (h12 : inner ℂ x₁ x₂ = 0) (h13 : inner ℂ x₁ x₃ = 0) (h23 : inner ℂ x₂ x₃ = 0) :
    Orthonormal ℂ ![x₀, x₁, x₂, x₃] := by
  rw [orthonormal_iff_ite]
  refine forall_fin_four ?_ ?_ ?_ ?_ <;> refine forall_fin_four ?_ ?_ ?_ ?_ <;>
    simp [h0, h1, h2, h3, h01, h02, h03, h12, h13, h23,
      inner_symm_eq_zero h01, inner_symm_eq_zero h02, inner_symm_eq_zero h03,
      inner_symm_eq_zero h12, inner_symm_eq_zero h13, inner_symm_eq_zero h23]

/-- Iterating `2 × 2` Hadamard rotations on an orthonormal quadruple `(w₀, w₁, u₀, u₁)` yields an
orthonormal quadruple `(w₀, e, f, g)` where `e = (u₀ + u₁) / √2`, `v = (u₀ - u₁) / √2`,
`f = (w₁ + v) / √2`, and `g = (w₁ - v) / √2`. -/
theorem orthonormal_iteratedHadamard4 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {w₀ w₁ u₀ u₁ : E} (hw₀ : ‖w₀‖ = 1) (hw₁ : ‖w₁‖ = 1) (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    (hw₀₁ : inner ℂ w₀ w₁ = 0) (hw₀u₀ : inner ℂ w₀ u₀ = 0) (hw₀u₁ : inner ℂ w₀ u₁ = 0)
    (hw₁u₀ : inner ℂ w₁ u₀ = 0) (hw₁u₁ : inner ℂ w₁ u₁ = 0) (hu₀₁ : inner ℂ u₀ u₁ = 0) :
    let v := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (u₀ - u₁);
    let e := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (u₀ + u₁);
    let f := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (w₁ + v);
    let g := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (w₁ - v);
    Orthonormal ℂ ![w₀, e, f, g] := by
  intro v e f g
  have hev : Orthonormal ℂ ![e, v] := orthonormal_hadamardPair hu₀ hu₁ hu₀₁
  have he_norm : ‖e‖ = 1 := hev.norm_eq_one 0
  have hv_norm : ‖v‖ = 1 := hev.norm_eq_one 1
  have hev_inner : inner ℂ e v = 0 := hev.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  have hw₁v : inner ℂ w₁ v = 0 := inner_hadamardMinus_eq_zero_right hw₁u₀ hw₁u₁
  have hfg : Orthonormal ℂ ![f, g] := orthonormal_hadamardPair hw₁ hv_norm hw₁v
  have hf_norm : ‖f‖ = 1 := hfg.norm_eq_one 0
  have hg_norm : ‖g‖ = 1 := hfg.norm_eq_one 1
  have hfg_inner : inner ℂ f g = 0 := hfg.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  have hw₀e : inner ℂ w₀ e = 0 := inner_hadamardPlus_eq_zero_right hw₀u₀ hw₀u₁
  have hw₀v : inner ℂ w₀ v = 0 := inner_hadamardMinus_eq_zero_right hw₀u₀ hw₀u₁
  have hw₀f : inner ℂ w₀ f = 0 := inner_hadamardPlus_eq_zero_right hw₀₁ hw₀v
  have hw₀g : inner ℂ w₀ g = 0 := inner_hadamardMinus_eq_zero_right hw₀₁ hw₀v
  have hew₁ : inner ℂ e w₁ = 0 :=
    inner_symm_eq_zero (inner_hadamardPlus_eq_zero_right hw₁u₀ hw₁u₁)
  have hef : inner ℂ e f = 0 := inner_hadamardPlus_eq_zero_right hew₁ hev_inner
  have heg : inner ℂ e g = 0 := inner_hadamardMinus_eq_zero_right hew₁ hev_inner
  exact orthonormal_four hw₀ he_norm hf_norm hg_norm hw₀e hw₀f hw₀g hef heg hfg_inner

end BlockAndHadamardBases

/-! ### Coordinate-plane Hadamard pairs -/

section HadamardPairs

/-- The `+` coordinate-plane Hadamard vector `(e_i + e_j) / √2` in `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def hadamardPlus (n : ℕ) (i j : Fin n) : EuclideanSpace ℂ (Fin n) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    (EuclideanSpace.single i (1 : ℂ) + EuclideanSpace.single j (1 : ℂ))

/-- The `-` coordinate-plane Hadamard vector `(e_i - e_j) / √2` in `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def hadamardMinus (n : ℕ) (i j : Fin n) : EuclideanSpace ℂ (Fin n) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    (EuclideanSpace.single i (1 : ℂ) - EuclideanSpace.single j (1 : ℂ))

/-- Definitional unfolding of `hadamardPlus`. -/
lemma hadamardPlus_def (n : ℕ) (i j : Fin n) :
    hadamardPlus n i j =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        (EuclideanSpace.single i (1 : ℂ) + EuclideanSpace.single j (1 : ℂ)) := by
  rfl

/-- Definitional unfolding of `hadamardMinus`. -/
lemma hadamardMinus_def (n : ℕ) (i j : Fin n) :
    hadamardMinus n i j =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        (EuclideanSpace.single i (1 : ℂ) - EuclideanSpace.single j (1 : ℂ)) := by
  rfl

/-- Coordinate evaluation of `hadamardPlus n i j` at index `k`. -/
@[simp, grind =]
lemma hadamardPlus_apply (n : ℕ) (i j k : Fin n) :
    hadamardPlus n i j k =
      (if k = i then (Real.sqrt 2 : ℂ)⁻¹ else 0) +
        (if k = j then (Real.sqrt 2 : ℂ)⁻¹ else 0) := by
  simp [hadamardPlus]

/-- Coordinate evaluation of `hadamardMinus n i j` at index `k`. -/
@[simp, grind =]
lemma hadamardMinus_apply (n : ℕ) (i j k : Fin n) :
    hadamardMinus n i j k =
      (if k = i then (Real.sqrt 2 : ℂ)⁻¹ else 0) -
        (if k = j then (Real.sqrt 2 : ℂ)⁻¹ else 0) := by
  simp [hadamardMinus, mul_sub]

/-- When `i ≠ j`, the `i`-th coordinate of `hadamardPlus n i j` is `1 / √2`. -/
lemma hadamardPlus_apply_left {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    hadamardPlus n i j i = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  simp [hij]

/-- When `i ≠ j`, the `j`-th coordinate of `hadamardPlus n i j` is `1 / √2`. -/
lemma hadamardPlus_apply_right {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    hadamardPlus n i j j = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  simp [hij.symm]

/-- For `k` distinct from both `i` and `j`, the `k`-th coordinate of `hadamardPlus n i j` is `0`. -/
lemma hadamardPlus_apply_of_ne {n : ℕ} {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) :
    hadamardPlus n i j k = 0 := by
  simp [hki, hkj]

/-- When `i ≠ j`, the `i`-th coordinate of `hadamardMinus n i j` is `1 / √2`. -/
lemma hadamardMinus_apply_left {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    hadamardMinus n i j i = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  simp [hij]

/-- When `i ≠ j`, the `j`-th coordinate of `hadamardMinus n i j` is `-1 / √2`. -/
lemma hadamardMinus_apply_right {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    hadamardMinus n i j j = -((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  simp [hij.symm]

/-- For `k` distinct from both `i` and `j`, the `k`-th coordinate of `hadamardMinus n i j` is
`0`. -/
lemma hadamardMinus_apply_of_ne {n : ℕ} {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) :
    hadamardMinus n i j k = 0 := by
  simp [hki, hkj]

private lemma hadamardPair_orthonormal_fin {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Orthonormal ℂ ![hadamardPlus n i j, hadamardMinus n i j] := by
  have hsingle := EuclideanSpace.orthonormal_single (ι := Fin n) (𝕜 := ℂ)
  exact orthonormal_hadamardPair (hsingle.norm_eq_one i) (hsingle.norm_eq_one j)
    (hsingle.inner_eq_zero hij)

/-- When `i ≠ j`, `hadamardPlus n i j` has unit norm. -/
theorem norm_hadamardPlus {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ‖hadamardPlus n i j‖ = 1 :=
  (hadamardPair_orthonormal_fin hij).norm_eq_one 0

/-- When `i ≠ j`, `hadamardMinus n i j` has unit norm. -/
theorem norm_hadamardMinus {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ‖hadamardMinus n i j‖ = 1 :=
  (hadamardPair_orthonormal_fin hij).norm_eq_one 1

/-- When `i ≠ j`, `hadamardPlus n i j` and `hadamardMinus n i j` are orthogonal. -/
theorem inner_hadamardPlus_hadamardMinus {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    inner ℂ (hadamardPlus n i j) (hadamardMinus n i j) = 0 :=
  (hadamardPair_orthonormal_fin hij).inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)

/-- When `i ≠ j`, `hadamardMinus n i j` and `hadamardPlus n i j` are orthogonal. -/
theorem inner_hadamardMinus_hadamardPlus {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    inner ℂ (hadamardMinus n i j) (hadamardPlus n i j) = 0 :=
  (hadamardPair_orthonormal_fin hij).inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)

/-! ### Global-phase separation for coordinate-plane Hadamard pairs -/

private lemma phaseEquiv_coord_eq_zero_iff {n : ℕ} {u v : EuclideanSpace ℂ (Fin n)}
    (h : PhaseEquiv u v) (k : Fin n) : u k = 0 ↔ v k = 0 := by
  obtain ⟨θ, rfl⟩ := phaseEquiv_iff.mp h
  simp [Complex.exp_ne_zero]

private lemma hadamardPlus_coord_eq_zero_iff {n : ℕ} {i j : Fin n} (hij : i ≠ j) (k : Fin n) :
    hadamardPlus n i j k = 0 ↔ k ≠ i ∧ k ≠ j := by
  by_cases hki : k = i
  · subst hki
    simp [hij]
  · by_cases hkj : k = j
    · subst hkj
      simp [hij.symm]
    · simp [hki, hkj]

private lemma hadamardMinus_coord_eq_zero_iff {n : ℕ} {i j : Fin n} (hij : i ≠ j) (k : Fin n) :
    hadamardMinus n i j k = 0 ↔ k ≠ i ∧ k ≠ j := by
  by_cases hki : k = i
  · subst hki
    simp [hij]
  · by_cases hkj : k = j
    · subst hkj
      simp [hij.symm]
    · simp [hki, hkj]

private lemma not_phaseEquiv_pair_single_aux {n : ℕ} {u : EuclideanSpace ℂ (Fin n)}
    {i j k : Fin n} (hij : i ≠ j) (hu : ∀ m, u m = 0 ↔ m ≠ i ∧ m ≠ j) :
    ¬ PhaseEquiv u (EuclideanSpace.single k (1 : ℂ)) := by
  intro h
  have hiff : ∀ m, m ≠ i ∧ m ≠ j ↔ m ≠ k := fun m ↦ by
    simpa [hu m] using phaseEquiv_coord_eq_zero_iff h m
  have hik : i = k := by simpa using (hiff i).not
  have hjk : j = k := by simpa using (hiff j).not
  exact hij (hik.trans hjk.symm)

private lemma not_phaseEquiv_pair_pair_aux {n : ℕ} {u v : EuclideanSpace ℂ (Fin n)}
    {i₁ j₁ i₂ j₂ : Fin n} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂) (hne : (i₁, j₁) ≠ (i₂, j₂))
    (hu : ∀ m, u m = 0 ↔ m ≠ i₁ ∧ m ≠ j₁) (hv : ∀ m, v m = 0 ↔ m ≠ i₂ ∧ m ≠ j₂) :
    ¬ PhaseEquiv u v := by
  intro h
  have hiff : ∀ m, m ≠ i₁ ∧ m ≠ j₁ ↔ m ≠ i₂ ∧ m ≠ j₂ := fun m ↦ by
    simpa [hu m, hv m] using phaseEquiv_coord_eq_zero_iff h m
  have hi₁ : i₁ = i₂ ∨ i₁ = j₂ := by
    have := (hiff i₁).not
    tauto
  have hj₁ : j₁ = i₂ ∨ j₁ = j₂ := by
    have := (hiff j₁).not
    tauto
  have hi₂ : i₂ = i₁ ∨ i₂ = j₁ := by
    have := (hiff i₂).not
    tauto
  have hj₂ : j₂ = i₁ ∨ j₂ = j₁ := by
    have := (hiff j₂).not
    tauto
  have hval : i₁.val = i₂.val ∧ j₁.val = j₂.val := by
    have : i₁.val < j₁.val := h₁
    have : i₂.val < j₂.val := h₂
    omega
  exact hne (Prod.ext (Fin.ext hval.1) (Fin.ext hval.2))

/-- For `i ≠ j`, `hadamardPlus n i j` and `hadamardMinus n i j` are not globally
phase-equivalent. -/
theorem not_phaseEquiv_hadamardPlus_hadamardMinus {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ¬ PhaseEquiv (hadamardPlus n i j) (hadamardMinus n i j) := by
  intro h
  obtain ⟨θ, hθ⟩ := phaseEquiv_iff.mp h
  have horth : inner ℂ (hadamardPlus n i j) (hadamardMinus n i j) = 0 :=
    inner_hadamardPlus_hadamardMinus hij
  have hnorm : inner ℂ (hadamardMinus n i j) (hadamardMinus n i j) = 1 :=
    inner_self_eq_one_of_norm_eq_one (norm_hadamardMinus hij)
  rw [hθ, inner_smul_left, hnorm, mul_one, starRingEnd_apply, star_eq_iff_star_eq,
    star_zero] at horth
  exact Complex.exp_ne_zero _ horth.symm

/-- For `i ≠ j`, `hadamardMinus n i j` and `hadamardPlus n i j` are not globally
phase-equivalent. -/
theorem not_phaseEquiv_hadamardMinus_hadamardPlus {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ¬ PhaseEquiv (hadamardMinus n i j) (hadamardPlus n i j) :=
  fun h ↦ not_phaseEquiv_hadamardPlus_hadamardMinus hij (phaseEquiv_symm h)

/-- For `i ≠ j`, `hadamardPlus n i j` is not globally phase-equivalent to any computational basis
vector `EuclideanSpace.single k (1 : ℂ)`. -/
theorem not_phaseEquiv_hadamardPlus_single {n : ℕ} {i j k : Fin n} (hij : i ≠ j) :
    ¬ PhaseEquiv (hadamardPlus n i j) (EuclideanSpace.single k (1 : ℂ)) :=
  not_phaseEquiv_pair_single_aux hij (hadamardPlus_coord_eq_zero_iff hij)

/-- For `i ≠ j`, no computational basis vector `EuclideanSpace.single k (1 : ℂ)` is globally
phase-equivalent to `hadamardPlus n i j`. -/
theorem not_phaseEquiv_single_hadamardPlus {n : ℕ} {i j k : Fin n} (hij : i ≠ j) :
    ¬ PhaseEquiv (EuclideanSpace.single k (1 : ℂ)) (hadamardPlus n i j) :=
  fun h ↦ not_phaseEquiv_hadamardPlus_single hij (phaseEquiv_symm h)

/-- For `i ≠ j`, `hadamardMinus n i j` is not globally phase-equivalent to any computational basis
vector `EuclideanSpace.single k (1 : ℂ)`. -/
theorem not_phaseEquiv_hadamardMinus_single {n : ℕ} {i j k : Fin n} (hij : i ≠ j) :
    ¬ PhaseEquiv (hadamardMinus n i j) (EuclideanSpace.single k (1 : ℂ)) :=
  not_phaseEquiv_pair_single_aux hij (hadamardMinus_coord_eq_zero_iff hij)

/-- For `i ≠ j`, no computational basis vector `EuclideanSpace.single k (1 : ℂ)` is globally
phase-equivalent to `hadamardMinus n i j`. -/
theorem not_phaseEquiv_single_hadamardMinus {n : ℕ} {i j k : Fin n} (hij : i ≠ j) :
    ¬ PhaseEquiv (EuclideanSpace.single k (1 : ℂ)) (hadamardMinus n i j) :=
  fun h ↦ not_phaseEquiv_hadamardMinus_single hij (phaseEquiv_symm h)

/-- Distinct ordered coordinate pairs `i₁ < j₁` and `i₂ < j₂` yield globally phase-inequivalent
vectors `hadamardPlus n i₁ j₁` and `hadamardPlus n i₂ j₂`. -/
theorem not_phaseEquiv_hadamardPlus_hadamardPlus {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n}
    (h₁ : i₁ < j₁) (h₂ : i₂ < j₂) (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    ¬ PhaseEquiv (hadamardPlus n i₁ j₁) (hadamardPlus n i₂ j₂) :=
  not_phaseEquiv_pair_pair_aux h₁ h₂ hne
    (hadamardPlus_coord_eq_zero_iff (ne_of_lt h₁))
    (hadamardPlus_coord_eq_zero_iff (ne_of_lt h₂))

/-- Distinct ordered coordinate pairs `i₁ < j₁` and `i₂ < j₂` yield globally phase-inequivalent
vectors `hadamardPlus n i₁ j₁` and `hadamardMinus n i₂ j₂`. -/
theorem not_phaseEquiv_hadamardPlus_hadamardMinus_of_ne {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n}
    (h₁ : i₁ < j₁) (h₂ : i₂ < j₂) (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    ¬ PhaseEquiv (hadamardPlus n i₁ j₁) (hadamardMinus n i₂ j₂) :=
  not_phaseEquiv_pair_pair_aux h₁ h₂ hne
    (hadamardPlus_coord_eq_zero_iff (ne_of_lt h₁))
    (hadamardMinus_coord_eq_zero_iff (ne_of_lt h₂))

/-- Distinct ordered coordinate pairs `i₁ < j₁` and `i₂ < j₂` yield globally phase-inequivalent
vectors `hadamardMinus n i₁ j₁` and `hadamardPlus n i₂ j₂`. -/
theorem not_phaseEquiv_hadamardMinus_hadamardPlus_of_ne {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n}
    (h₁ : i₁ < j₁) (h₂ : i₂ < j₂) (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    ¬ PhaseEquiv (hadamardMinus n i₁ j₁) (hadamardPlus n i₂ j₂) :=
  not_phaseEquiv_pair_pair_aux h₁ h₂ hne
    (hadamardMinus_coord_eq_zero_iff (ne_of_lt h₁))
    (hadamardPlus_coord_eq_zero_iff (ne_of_lt h₂))

/-- Distinct ordered coordinate pairs `i₁ < j₁` and `i₂ < j₂` yield globally phase-inequivalent
vectors `hadamardMinus n i₁ j₁` and `hadamardMinus n i₂ j₂`. -/
theorem not_phaseEquiv_hadamardMinus_hadamardMinus {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n}
    (h₁ : i₁ < j₁) (h₂ : i₂ < j₂) (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    ¬ PhaseEquiv (hadamardMinus n i₁ j₁) (hadamardMinus n i₂ j₂) :=
  not_phaseEquiv_pair_pair_aux h₁ h₂ hne
    (hadamardMinus_coord_eq_zero_iff (ne_of_lt h₁))
    (hadamardMinus_coord_eq_zero_iff (ne_of_lt h₂))

end HadamardPairs

end PaperLib
