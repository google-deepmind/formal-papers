module

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.Plethystic
public import PaperLib.AlgebraicGeometry.FlagVarieties.GrassmannianCell
public import PaperLib.Combinatorics.SymmetricFunction.HookContent

/-!
# Three-Dimensional Young Diagrams, Plane Partitions, Diagonal Slicing, and MacMahon's Theorem

Combinatorial and algebraic theory of torus-fixed zero-dimensional subschemes of $\mathbb{A}^3_k$,
$3$-dimensional Young diagrams (`SolidYoungDiagram`), plane partitions (`PlanePartition`), bounded
$a \times b \times c$ box partitions (`PlanePartition.FitsInBox`, `BoxPlanePartition`), monomial
colength ideals (`SolidYoungDiagram.monomialIdeal`, `SolidYoungDiagram.quotientBasis`),
Okounkov--Reshetikhin--Vafa diagonal slicing (`PlanePartition.diagSliceEquiv`), rectangular
semistandard tableau bijections (`BoxPlanePartition.equivBoundedSSYT`), and MacMahon's box and
infinite-product generating theorems (`PlanePartition.generatingSeries_eq_macMahonSeries`).

## Main declarations
- `SolidYoungDiagram`, `SolidYoungDiagram.volume`, `PlanePartition`, `PlanePartition.support`,
  `PlanePartition.volume`, `PlanePartition.FitsInBox`, `BoxPlanePartition`.
- `SolidYoungDiagram.equivPlanePartition`, `SolidYoungDiagram.permEquiv`,
  `SolidYoungDiagram.monomialIdeal`, `SolidYoungDiagram.quotientBasis`,
  `SolidYoungDiagram.finrank_quotient_monomialIdeal`, `SolidYoungDiagram.monomialIdeal_injective`.
- `PlanePartition.diagSlice`, `PlanePartition.IsInterlacingDiagChain`,
  `PlanePartition.diagSliceEquiv`, `PlanePartition.volume_eq_finsum_card_diagSlice`.
- `BoxPlanePartition.equivBoundedSSYT`, `BoxPlanePartition.sum_mul_weight_equivBoundedSSYT`,
  `BoxPlanePartition.sum_pow_volume_mul_prod_one_sub`,
  `BoxPlanePartition.sum_pow_volume_mul_triple_prod_one_sub`,
  `BoxPlanePartition.card_mul_triple_prod_eq`.
- `PlanePartition.generatingSeries`, `PlanePartition.coeff_generatingSeries_eq_coeff_prod`,
  `PlanePartition.generatingSeries_eq_macMahonSeries`,
  `PlanePartition.hasProd_macMahon_generatingSeries`,
  `PlanePartition.tprod_macMahon_eq_generatingSeries`, `PlanePartition.natCard_volume_zero`,
  `PlanePartition.natCard_volume_one`, `PlanePartition.natCard_volume_two`,
  `PlanePartition.natCard_volume_three`.

## References

* Bernhard Heim, Markus Neuhauser, *Log-Concavity of Infinite Product Generating Functions*,
  arXiv:2202.00627 (2022) (source licensed under CC BY 4.0).
-/

public section

/-! ### Three-dimensional Young diagrams and plane partitions -/

/-- A **$3$-dimensional Young diagram** (or solid diagram) is a finite subset of $\mathbb{N}^3$
downward closed under the coordinatewise product partial order. -/
@[ext]
structure SolidYoungDiagram where
  /-- The finite set of lattice cells in $\mathbb{N}^3$ belonging to the solid diagram. -/
  cells : Finset (ℕ × ℕ × ℕ)
  /-- Downward closure of `cells` in the coordinatewise product order on $\mathbb{N}^3$. -/
  isLowerSet : IsLowerSet (cells : Set (ℕ × ℕ × ℕ))

namespace SolidYoungDiagram
/-- `SetLike` membership of lattice cells in $\mathbb{N}^3$ for a `SolidYoungDiagram`. -/
instance instSetLike : SetLike SolidYoungDiagram (ℕ × ℕ × ℕ) where
  coe D := D.cells
  coe_injective _ _ h := by rwa [SolidYoungDiagram.ext_iff, ← Finset.coe_inj]

/-- Inclusion partial order on $3$-dimensional Young diagrams. -/
instance instPartialOrder : PartialOrder SolidYoungDiagram := .ofSetLike SolidYoungDiagram

/-- The empty solid diagram as bottom element. -/
instance instOrderBot : OrderBot SolidYoungDiagram where
  bot := ⟨∅, by rw [Finset.coe_empty]; exact isLowerSet_empty⟩
  bot_le _ _ hx := absurd hx (Finset.notMem_empty _)

/-- Membership in `D.cells` is equivalent to `SetLike` membership in `D`. -/
@[simp, grind =] theorem mem_cells {D : SolidYoungDiagram} {x : ℕ × ℕ × ℕ} :
    x ∈ D.cells ↔ x ∈ D := Iff.rfl

/-- Membership in `SolidYoungDiagram.mk cells h` is membership in `cells`. -/
@[simp] theorem mem_mk {cells : Finset (ℕ × ℕ × ℕ)} {h : IsLowerSet (cells : Set (ℕ × ℕ × ℕ))}
    {x : ℕ × ℕ × ℕ} : x ∈ mk cells h ↔ x ∈ cells := Iff.rfl

/-- The cell finset of the empty solid diagram `⊥` is `∅`. -/
@[simp] theorem cells_bot : (⊥ : SolidYoungDiagram).cells = ∅ := by rfl

/-- No lattice cell belongs to the empty solid diagram `⊥`. -/
@[simp] theorem notMem_bot (x : ℕ × ℕ × ℕ) : x ∉ (⊥ : SolidYoungDiagram) := Finset.notMem_empty x

/-- Decidable cell membership in a `SolidYoungDiagram`. -/
instance decidableMem (D : SolidYoungDiagram) : DecidablePred (· ∈ D) :=
  inferInstanceAs (DecidablePred (· ∈ D.cells))

/-- Downward closure of membership in a `SolidYoungDiagram` along all three coordinates. -/
theorem mem_of_le (D : SolidYoungDiagram) {x y : ℕ × ℕ × ℕ} (hxy : x ≤ y) (hy : y ∈ D) :
    x ∈ D := D.isLowerSet hxy hy

/-- The **volume** (number of cells) $|\Pi|$ of a $3$-dimensional Young diagram. -/
def volume (D : SolidYoungDiagram) : ℕ := D.cells.card

/-- Explicit cardinality formula for `SolidYoungDiagram.volume`. -/
theorem volume_def (D : SolidYoungDiagram) : D.volume = D.cells.card := by rfl

/-- The empty solid diagram `⊥` has volume `0`. -/
@[simp] theorem volume_bot : (⊥ : SolidYoungDiagram).volume = 0 := by rfl

/-- The volume of `SolidYoungDiagram.mk cells h` is `cells.card`. -/
@[simp] theorem volume_mk (cells : Finset (ℕ × ℕ × ℕ)) (h : IsLowerSet (cells : Set (ℕ × ℕ × ℕ))) :
    (mk cells h).volume = cells.card := by rfl

/-- The single-box solid diagram $\{(0, 0, 0)\} \subseteq \mathbb{N}^3$. -/
def unitBox : SolidYoungDiagram := ⟨{(0, 0, 0)}, fun _ _ hxy hy ↦ by
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hy ⊢; subst hy
  exact nonpos_iff_eq_zero.mp hxy⟩

/-- The single-box solid diagram `unitBox` has volume `1`. -/
@[simp] theorem volume_unitBox : unitBox.volume = 1 := by rfl

/-- Distinct $3$-dimensional Young diagrams (`⊥` vs `unitBox`). -/
instance instNontrivial : Nontrivial SolidYoungDiagram :=
  ⟨⟨⊥, unitBox, fun h ↦ by have := congrArg volume h; simp at this⟩⟩

private def permTuple (σ : Equiv.Perm (Fin 3)) : (ℕ × ℕ × ℕ) ≃o (ℕ × ℕ × ℕ) :=
  let tf (x : ℕ × ℕ × ℕ) : Fin 3 → ℕ := fun i ↦ match i with | 0 => x.1 | 1 => x.2.1 | 2 => x.2.2
  let of (f : Fin 3 → ℕ) : ℕ × ℕ × ℕ := (f 0, f 1, f 2)
  have hg (f : Fin 3 → ℕ) (j : Fin 3) : tf (of f) j = f j := by fin_cases j <;> rfl
  have hle (u v : ℕ × ℕ × ℕ) : u ≤ v ↔ ∀ i : Fin 3, tf u i ≤ tf v i :=
    ⟨fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1, h 2⟩⟩
  { toFun := fun x ↦ of (tf x ∘ σ.symm), invFun := fun x ↦ of (tf x ∘ σ)
    left_inv := fun x ↦ by
      have h (i : Fin 3) : (tf (of (tf x ∘ σ.symm)) ∘ σ) i = tf x i := by simp [Function.comp, hg]
      exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))
    right_inv := fun x ↦ by
      have h (i : Fin 3) : (tf (of (tf x ∘ σ)) ∘ σ.symm) i = tf x i := by simp [Function.comp, hg]
      exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))
    map_rel_iff' := fun {_ _} ↦ by
      rw [hle, hle]
      exact ⟨fun h i ↦ by simpa [hg] using h (σ i), fun h i ↦ by simpa [hg] using h (σ.symm i)⟩ }

/-- **$S_3$-coordinate permutation symmetry** on $3$-dimensional Young diagrams. -/
def permEquiv (σ : Equiv.Perm (Fin 3)) : SolidYoungDiagram ≃o SolidYoungDiagram where
  toFun D := ⟨D.cells.map (permTuple σ).toEquiv.toEmbedding, fun _ _ hxy hy ↦ by
    rw [Finset.mem_coe, Finset.mem_map_equiv] at hy ⊢
    exact D.isLowerSet ((permTuple σ).symm.monotone hxy) hy⟩
  invFun D := ⟨D.cells.map (permTuple σ).symm.toEquiv.toEmbedding, fun _ _ hxy hy ↦ by
    rw [Finset.mem_coe, Finset.mem_map_equiv] at hy ⊢
    exact D.isLowerSet ((permTuple σ).monotone hxy) hy⟩
  left_inv _ := by ext; simp [Finset.mem_map_equiv]
  right_inv _ := by ext; simp [Finset.mem_map_equiv]
  map_rel_iff' :=
    ⟨fun h x hx ↦ Finset.mem_map.mp (h (Finset.mem_map.mpr ⟨x, hx, rfl⟩)) |> fun ⟨_, hy, heq⟩ ↦
      (permTuple σ).toEquiv.toEmbedding.injective heq ▸ hy,
     fun h _ hy ↦ Finset.mem_map.mp hy |> fun ⟨x, hx, heq⟩ ↦
      heq ▸ Finset.mem_map.mpr ⟨x, h hx, rfl⟩⟩

/-- Coordinate permutations preserve the volume of a $3$-dimensional Young diagram. -/
@[simp] theorem volume_permEquiv (σ : Equiv.Perm (Fin 3)) (D : SolidYoungDiagram) :
    (D.permEquiv σ).volume = D.volume := Finset.card_map _
end SolidYoungDiagram

/-- A **plane partition** is a finitely supported function $\pi \colon \mathbb{N} \to \mathbb{N} \to
\mathbb{N}$ that is antitone (weakly decreasing) in both coordinates. -/
@[ext]
structure PlanePartition where
  /-- Entry $\pi(i, j) \in \mathbb{N}$ at row $i$ and column $j$. -/
  entry : ℕ → ℕ → ℕ
  /-- Weak decrease in both coordinates: $i_1 \le i_2 \wedge j_1 \le j_2 \implies \pi(i_2, j_2) \le
  \pi(i_1, j_1)$. -/
  antitone : ∀ ⦃i₁ i₂ j₁ j₂ : ℕ⦄, i₁ ≤ i₂ → j₁ ≤ j₂ → entry i₂ j₂ ≤ entry i₁ j₁
  /-- Finiteness of the support $\{(i, j) \in \mathbb{N}^2 \mid \pi(i, j) \neq 0\}$. -/
  finite_support : {p : ℕ × ℕ | entry p.1 p.2 ≠ 0}.Finite

namespace PlanePartition
/-- `FunLike` coercion of a `PlanePartition` to `ℕ → ℕ → ℕ`. -/
instance instFunLike : FunLike PlanePartition ℕ (ℕ → ℕ) where
  coe π := π.entry
  coe_injective π₁ π₂ h := by cases π₁; cases π₂; congr

/-- The `entry` field of a `PlanePartition` agrees with its `FunLike` coercion. -/
@[simp] theorem entry_eq_coe (π : PlanePartition) : π.entry = (π : ℕ → ℕ → ℕ) := by rfl

/-- Evaluating `PlanePartition.mk e ha hf` at `(i, j)` returns `e i j`. -/
@[simp] theorem mk_apply (e : ℕ → ℕ → ℕ) (ha hf) (i j : ℕ) :
    (mk e ha hf : PlanePartition) i j = e i j := by rfl

/-- Pointwise extensionality of plane partitions. -/
theorem ext_iff_apply {π₁ π₂ : PlanePartition} : π₁ = π₂ ↔ ∀ i j, π₁ i j = π₂ i j :=
  ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ PlanePartition.ext (funext fun i ↦ funext (h i))⟩

/-- Pointwise partial order on `PlanePartition`. -/
instance instPartialOrder : PartialOrder PlanePartition where
  le π₁ π₂ := ∀ i j, π₁ i j ≤ π₂ i j
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ i j := (h₁₂ i j).trans (h₂₃ i j)
  le_antisymm _ _ h₁₂ h₂₁ := ext_iff_apply.mpr fun i j ↦ le_antisymm (h₁₂ i j) (h₂₁ i j)

/-- Pointwise characterization of the partial order on `PlanePartition`. -/
@[grind =] theorem le_def {π₁ π₂ : PlanePartition} :
    π₁ ≤ π₂ ↔ ∀ i j, π₁ i j ≤ π₂ i j := Iff.rfl

/-- The identically zero plane partition as bottom element. -/
instance instOrderBot : OrderBot PlanePartition where
  bot := ⟨fun _ _ ↦ 0, fun _ _ _ _ _ _ ↦ le_rfl, by simp⟩
  bot_le _ _ _ := Nat.zero_le _

/-- Every entry of the empty plane partition `⊥` equals `0`. -/
@[simp] theorem bot_apply (i j : ℕ) : (⊥ : PlanePartition) i j = 0 := by rfl

/-- The finite support $\{(i, j) \in \mathbb{N}^2 \mid \pi(i, j) \neq 0\}$ of a plane partition. -/
noncomputable def support (π : PlanePartition) : Finset (ℕ × ℕ) := π.finite_support.toFinset

/-- A pair `(i, j)` lies in `π.support` if and only if `π i j ≠ 0`. -/
@[simp, grind =] theorem mem_support {π : PlanePartition} {p : ℕ × ℕ} :
    p ∈ π.support ↔ π p.1 p.2 ≠ 0 := π.finite_support.mem_toFinset

/-- The support of the empty plane partition `⊥` is `∅`. -/
@[simp] theorem support_bot : (⊥ : PlanePartition).support = ∅ := by ext; simp

/-- The **volume** $|\pi| = \sum_{(i, j) \in \mathrm{supp}(\pi)} \pi(i, j)$ of a plane partition. -/
noncomputable def volume (π : PlanePartition) : ℕ := ∑ p ∈ π.support, π p.1 p.2

/-- Explicit support-sum formula for `PlanePartition.volume`. -/
theorem volume_def (π : PlanePartition) : π.volume = ∑ p ∈ π.support, π p.1 p.2 := by rfl

/-- The empty plane partition `⊥` has volume `0`. -/
@[simp] theorem volume_bot : (⊥ : PlanePartition).volume = 0 := by simp [volume]

/-- Single-cell plane partition of height $1$ at $(0, 0)$. -/
def unitPart : PlanePartition :=
  ⟨fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0, fun _ _ _ _ _ _ ↦ by split_ifs <;> omega,
    (Set.finite_singleton (0, 0)).subset fun ⟨_, _⟩ h ↦ by
      simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, Classical.not_forall, one_ne_zero,
        not_false_eq_true, exists_prop, and_true] at h
      exact Prod.ext h.1 h.2⟩

/-- The single-cell plane partition `unitPart` has volume `1`. -/
@[simp] theorem volume_unitPart : unitPart.volume = 1 := by
  have hs : unitPart.support = {(0, 0)} := by ext ⟨i, j⟩; simp [unitPart]
  rw [volume, hs, Finset.sum_singleton]; rfl

/-- Distinct plane partitions (`⊥` vs `unitPart`). -/
instance instNontrivial : Nontrivial PlanePartition :=
  ⟨⟨⊥, unitPart, fun h ↦ by have := congrArg volume h; simp at this⟩⟩

/-- Predicate asserting that a plane partition $\pi$ fits inside the $a \times b \times c$ box:
$\pi(i, j) \le c$ everywhere and $\pi(i, j) = 0$ whenever $a \le i$ or $b \le j$. -/
def FitsInBox (a b c : ℕ) (π : PlanePartition) : Prop :=
  (∀ i j, π i j ≤ c) ∧ ∀ i j, (a ≤ i ∨ b ≤ j) → π i j = 0

/-- Explicit proposition formula for `PlanePartition.FitsInBox`. -/
theorem fitsInBox_def (a b c : ℕ) (π : PlanePartition) :
    π.FitsInBox a b c = ((∀ i j, π i j ≤ c) ∧ ∀ i j, (a ≤ i ∨ b ≤ j) → π i j = 0) := by rfl

/-- Pointwise characterization of `PlanePartition.FitsInBox`. -/
@[grind =] theorem fitsInBox_iff {a b c : ℕ} {π : PlanePartition} :
    π.FitsInBox a b c ↔ (∀ i j, π i j ≤ c) ∧ ∀ i j, (a ≤ i ∨ b ≤ j) → π i j = 0 := Iff.rfl

/-- The empty plane partition fits inside every $a \times b \times c$ box. -/
theorem fitsInBox_bot (a b c : ℕ) : (⊥ : PlanePartition).FitsInBox a b c :=
  ⟨fun _ _ ↦ Nat.zero_le c, fun _ _ _ ↦ rfl⟩

/-- When $\pi \in \mathrm{PP}(a, b, c)$, its volume equals $\sum_{i < a} \sum_{j < b} \pi(i, j)$. -/
theorem volume_eq_sum_range_of_fitsInBox {a b c : ℕ} {π : PlanePartition}
    (hπ : π.FitsInBox a b c) :
    π.volume = ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, π i j := by
  rw [volume, ← Finset.sum_product']
  refine Finset.sum_subset (fun p hp ↦ ?_) fun _ _ hnot ↦ by
    by_contra hne; exact hnot (mem_support.mpr hne)
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
  by_contra h; exact (mem_support.mp hp) (hπ.2 p.1 p.2 (by omega))

/-- Positive `[Nontrivial]` witness for `PlanePartition.FitsInBox`. -/
theorem exists_nontrivial_fitsInBox : ∃ π : PlanePartition, π ≠ ⊥ ∧ π.FitsInBox 1 1 1 :=
  ⟨unitPart, fun h ↦ by have := congrArg volume h; simp at this,
    ⟨fun _ _ ↦ by simp only [unitPart, mk_apply]; split_ifs <;> omega,
     fun _ _ _ ↦ by simp only [unitPart, mk_apply]; exact ite_eq_right_iff.mpr fun _ ↦ by omega⟩⟩

/-- Negative `[Nontrivial]` witness for `PlanePartition.FitsInBox`. -/
theorem exists_nontrivial_not_fitsInBox (a b c : ℕ) :
    ∃ π : PlanePartition, ¬ π.FitsInBox a b c :=
  ⟨⟨fun i j ↦ if i ≤ a ∧ j ≤ b then c + 1 else 0, fun _ _ _ _ _ _ ↦ by split_ifs <;> omega,
    ((Finset.range (a + 1) ×ˢ Finset.range (b + 1)).finite_toSet).subset fun ⟨_, _⟩ h ↦ by
      simp only [Set.mem_ofPred_eq] at h
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      by_contra hnot; exact h (ite_eq_right_iff.mpr fun _ ↦ by omega)⟩,
    fun hfit ↦ by have hle := hfit.1 0 0; simp at hle⟩
end PlanePartition

/-- The type $\mathrm{PP}(a, b, c)$ of plane partitions fitting inside an $a \times b \times c$
box. -/
abbrev BoxPlanePartition (a b c : ℕ) : Type := {π : PlanePartition // π.FitsInBox a b c}

/-! ### Order isomorphism between 3D Young diagrams and plane partitions -/

namespace SolidYoungDiagram
private lemma lt_volume_add_one_of_mem (D : SolidYoungDiagram) {i j k : ℕ} (h : (i, j, k) ∈ D) :
    k < D.volume + 1 := by
  have hc := Finset.card_le_card (show (Finset.range (k + 1)).map
      ⟨fun m ↦ (i, j, m), fun _ _ hm ↦ by injection hm with _ hm'; injection hm'⟩ ⊆ D.cells from
    fun _ hx ↦ Finset.mem_map.mp hx |> fun ⟨m, hm, hr⟩ ↦ hr ▸ D.mem_of_le (x := (i, j, m))
      (y := (i, j, k)) ⟨le_rfl, le_rfl, Nat.le_of_lt_succ (Finset.mem_range.mp hm)⟩ h)
  rw [Finset.card_map, Finset.card_range] at hc; rw [volume]; omega

/-- Vertical column height $\pi_D(i, j) = |\{k \in \mathbb{N} \mid (i, j, k) \in D\}|$. -/
def colHeight (D : SolidYoungDiagram) (i j : ℕ) : ℕ :=
  ((Finset.range (D.volume + 1)).filter fun k ↦ (i, j, k) ∈ D).card

private lemma mem_iff_lt_colHeight (D : SolidYoungDiagram) {i j k : ℕ} :
    (i, j, k) ∈ D ↔ k < D.colHeight i j := by
  classical
  refine ⟨fun hk ↦ ?_, fun hlt ↦ ?_⟩
  · have hc := Finset.card_le_card (show Finset.range (k + 1) ⊆
        (Finset.range (D.volume + 1)).filter fun m ↦ (i, j, m) ∈ D from fun m hm ↦ by
      have hmD := D.mem_of_le (x := (i, j, m)) (y := (i, j, k))
        ⟨le_rfl, le_rfl, Nat.le_of_lt_succ (Finset.mem_range.mp hm)⟩ hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (D.lt_volume_add_one_of_mem hmD), hmD⟩)
    rw [Finset.card_range] at hc; exact Nat.lt_of_succ_le hc
  · by_contra hnot
    have hsub : ((Finset.range (D.volume + 1)).filter fun m ↦ (i, j, m) ∈ D) ⊆ Finset.range k :=
      fun m hm ↦ Finset.mem_range.mpr (by
        by_contra hge; exact hnot (D.mem_of_le (x := (i, j, k)) (y := (i, j, m))
          ⟨le_rfl, le_rfl, not_lt.mp hge⟩ (Finset.mem_filter.mp hm).2))
    exact not_le_of_gt hlt ((Finset.card_le_card hsub).trans_eq (Finset.card_range k))

/-- Plane partition $\pi_D$ of vertical column heights of a solid Young diagram $D$. -/
def toPlanePartition (D : SolidYoungDiagram) : PlanePartition :=
  ⟨D.colHeight, fun i₁ i₂ j₁ j₂ hi hj ↦ by
    by_contra hlt; exact lt_irrefl _ ((D.mem_iff_lt_colHeight).mp
      (D.mem_of_le (x := (i₁, j₁, D.colHeight i₁ j₁)) (y := (i₂, j₂, D.colHeight i₁ j₁))
        ⟨hi, hj, le_rfl⟩ ((D.mem_iff_lt_colHeight).mpr (not_le.mp hlt)))),
    ((D.cells.image fun x ↦ (x.1, x.2.1)).finite_toSet).subset fun ⟨i, j⟩ hij ↦
      Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨(i, j, 0), (D.mem_iff_lt_colHeight).mpr (Nat.pos_of_ne_zero hij), rfl⟩)⟩

/-- Solid Young diagram $\{(i, j, k) \in \mathbb{N}^3 \mid k < \pi(i, j)\}$ of a plane partition. -/
noncomputable def ofPlanePartition (π : PlanePartition) : SolidYoungDiagram where
  cells := π.support.biUnion fun p ↦ (Finset.range (π p.1 p.2)).map
    ⟨fun k ↦ (p.1, p.2, k), fun _ _ hk ↦ by injection hk with _ hk'; injection hk'⟩
  isLowerSet b a hba h₂ := by
    rcases b with ⟨i₂, j₂, k₂⟩; rcases a with ⟨i₁, j₁, k₁⟩
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_map, Finset.mem_range] at h₂ ⊢
    obtain ⟨⟨u, v⟩, _, m, hm, heq⟩ := h₂; dsimp only at heq
    injection heq with hu heq'; injection heq' with hv hm_eq; subst hu hv hm_eq
    have hk₁ : k₁ < π i₁ j₁ := lt_of_le_of_lt hba.2.2 (lt_of_lt_of_le hm (π.antitone hba.1 hba.2.1))
    exact ⟨(i₁, j₁),
      PlanePartition.mem_support.mpr (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt hk₁)),
      k₁, hk₁, rfl⟩

/-- Membership in `SolidYoungDiagram.ofPlanePartition π` is `x.2.2 < π x.1 x.2.1`. -/
@[simp, grind =] theorem mem_ofPlanePartition {π : PlanePartition} {x : ℕ × ℕ × ℕ} :
    x ∈ ofPlanePartition π ↔ x.2.2 < π x.1 x.2.1 := by
  rcases x with ⟨i, j, k⟩; change (i, j, k) ∈ (ofPlanePartition π).cells ↔ k < π i j
  simp only [ofPlanePartition, Finset.mem_biUnion, Finset.mem_map, Finset.mem_range,
    PlanePartition.mem_support]
  exact ⟨fun ⟨⟨_, _⟩, _, _, hm, heq⟩ ↦ by
      dsimp only at heq; injection heq with hu heq'; injection heq' with hv hm_eq
      subst hu hv hm_eq; exact hm,
    fun hk ↦ ⟨(i, j), Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt hk), k, hk, rfl⟩⟩

/-- **Order isomorphism between $3$-dimensional Young diagrams and plane partitions** via vertical
column heights. -/
noncomputable def equivPlanePartition : SolidYoungDiagram ≃o PlanePartition where
  toFun := toPlanePartition
  invFun := ofPlanePartition
  left_inv D := by ext ⟨i, j, k⟩; exact mem_ofPlanePartition.trans D.mem_iff_lt_colHeight.symm
  right_inv π := PlanePartition.ext_iff_apply.mpr fun i j ↦ by
    refine le_antisymm ?_ ?_ <;> by_contra h
    · exact lt_irrefl _
        (mem_ofPlanePartition.mp (((ofPlanePartition π).mem_iff_lt_colHeight).mpr (not_le.mp h)))
    · exact lt_irrefl _
        (((ofPlanePartition π).mem_iff_lt_colHeight).mp (mem_ofPlanePartition.mpr (not_le.mp h)))
  map_rel_iff' {D₁ D₂} :=
    ⟨fun h ⟨i, j, k⟩ hx ↦
      (D₂.mem_iff_lt_colHeight).mpr (lt_of_lt_of_le ((D₁.mem_iff_lt_colHeight).mp hx) (h i j)),
     fun h i j ↦ by
      by_contra hlt; exact lt_irrefl _
        ((D₂.mem_iff_lt_colHeight).mp (h ((D₁.mem_iff_lt_colHeight).mpr (not_le.mp hlt))))⟩

/-- Evaluating `SolidYoungDiagram.equivPlanePartition D` at `(i, j)` gives `D.colHeight i j`. -/
@[simp] theorem equivPlanePartition_apply (D : SolidYoungDiagram) (i j : ℕ) :
    equivPlanePartition D i j = D.colHeight i j := by rfl

/-- Membership in `SolidYoungDiagram.equivPlanePartition.symm π` is `x.2.2 < π x.1 x.2.1`. -/
@[simp] theorem mem_equivPlanePartition_symm {π : PlanePartition} {x : ℕ × ℕ × ℕ} :
    x ∈ equivPlanePartition.symm π ↔ x.2.2 < π x.1 x.2.1 := mem_ofPlanePartition

/-- Volume preservation of `SolidYoungDiagram.equivPlanePartition.symm`: $|\Pi(\pi)| = |\pi|$. -/
@[simp] theorem volume_symm_equivPlanePartition (π : PlanePartition) :
    (equivPlanePartition.symm π).volume = π.volume := by
  let fiber (p : ℕ × ℕ) : Finset (ℕ × ℕ × ℕ) := (Finset.range (π p.1 p.2)).map
    ⟨fun k ↦ (p.1, p.2, k), fun _ _ hk ↦ by injection hk with _ hk'; injection hk'⟩
  change (π.support.biUnion fiber).card = ∑ p ∈ π.support, π p.1 p.2; rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun p _ ↦ by
      dsimp only [fiber]; rw [Finset.card_map, Finset.card_range]
  · intro p₁ _ p₂ _ hne; exact Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_map.mp hx₁; obtain ⟨k₂, _, heq⟩ := Finset.mem_map.mp hx₂
      change (p₂.1, p₂.2, k₂) = (p₁.1, p₁.2, k₁) at heq
      injection heq with h1 heq'; injection heq' with h2 _; exact hne (Prod.ext h1 h2).symm

/-- Volume preservation of `SolidYoungDiagram.equivPlanePartition`: $|\pi_\Pi| = |\Pi|$. -/
@[simp] theorem volume_equivPlanePartition (D : SolidYoungDiagram) :
    (equivPlanePartition D).volume = D.volume := by
  conv_rhs => rw [← equivPlanePartition.symm_apply_apply D, volume_symm_equivPlanePartition]
end SolidYoungDiagram

namespace PlanePartition
/-- Box characterization on solid diagrams: $\pi \in \mathrm{PP}(a, b, c)$ iff every cell of
$\Pi(\pi)$ lies strictly inside $a \times b \times c$. -/
theorem fitsInBox_iff_forall_mem_symm {a b c : ℕ} {π : PlanePartition} :
    π.FitsInBox a b c ↔
      ∀ x ∈ SolidYoungDiagram.equivPlanePartition.symm π, x.1 < a ∧ x.2.1 < b ∧ x.2.2 < c := by
  rw [fitsInBox_iff]
  refine ⟨fun ⟨hc, hab⟩ ⟨i, j, k⟩ hm ↦ ?_, fun h ↦ ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · rw [SolidYoungDiagram.mem_equivPlanePartition_symm] at hm
    exact ⟨by by_contra ha; exact absurd (hab i j (Or.inl (not_lt.mp ha)) ▸ hm) (Nat.not_lt_zero k),
      by by_contra hb; exact absurd (hab i j (Or.inr (not_lt.mp hb)) ▸ hm) (Nat.not_lt_zero k),
      lt_of_lt_of_le hm (hc i j)⟩
  · by_cases h0 : π i j = 0
    · omega
    · have hm : (i, j, π i j - 1) ∈ SolidYoungDiagram.equivPlanePartition.symm π :=
        SolidYoungDiagram.mem_equivPlanePartition_symm.mpr
          (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos)
      have hk : π i j - 1 < c := (h (i, j, π i j - 1) hm).2.2; omega
  · by_contra hne
    have hm : (i, j, 0) ∈ SolidYoungDiagram.equivPlanePartition.symm π :=
      SolidYoungDiagram.mem_equivPlanePartition_symm.mpr (Nat.pos_of_ne_zero hne)
    have hab : i < a ∧ j < b := ⟨(h (i, j, 0) hm).1, (h (i, j, 0) hm).2.1⟩; omega
end PlanePartition

/-! ### Zero-dimensional monomial colength ideals on $\mathbb{A}^3_k$ -/

namespace SolidYoungDiagram
private noncomputable def vec3Equiv : (ℕ × ℕ × ℕ) ≃ (Fin 3 →₀ ℕ) where
  toFun x := Finsupp.equivFunOnFinite.symm ![x.1, x.2.1, x.2.2]
  invFun d := (d 0, d 1, d 2)
  left_inv x := by
    change (Finsupp.equivFunOnFinite.symm _ 0, Finsupp.equivFunOnFinite.symm _ 1,
      Finsupp.equivFunOnFinite.symm _ 2) = x; simp
  right_inv d := by ext i; change (![d 0, d 1, d 2] : Fin 3 → ℕ) i = d i; fin_cases i <;> rfl

private lemma monom3_eq_monomial (k : Type*) [CommSemiring k] (x : ℕ × ℕ × ℕ) :
    (MvPolynomial.X 0 ^ x.1 * MvPolynomial.X 1 ^ x.2.1 * MvPolynomial.X 2 ^ x.2.2 :
      MvPolynomial (Fin 3) k) = MvPolynomial.monomial (vec3Equiv x) 1 := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun i ↦ pow_zero (MvPolynomial.X i)), Fin.prod_univ_three]
  simp [vec3Equiv, mul_assoc]

/-- The zero-dimensional torus-invariant **monomial ideal** $I_D \subseteq k[X_0, X_1, X_2]$
spanned by $\{X_0^i X_1^j X_2^m \mid (i, j, m) \notin D\}$. -/
noncomputable def monomialIdeal (k : Type*) [CommSemiring k] (D : SolidYoungDiagram) :
    Ideal (MvPolynomial (Fin 3) k) :=
  Ideal.span {MvPolynomial.X 0 ^ x.1 * MvPolynomial.X 1 ^ x.2.1 * MvPolynomial.X 2 ^ x.2.2 |
    (x : ℕ × ℕ × ℕ) (_ : x ∉ D)}

/-- Definitional span formula for `SolidYoungDiagram.monomialIdeal`. -/
theorem monomialIdeal_def (k : Type*) [CommSemiring k] (D : SolidYoungDiagram) :
    D.monomialIdeal k = Ideal.span
      {MvPolynomial.X 0 ^ x.1 * MvPolynomial.X 1 ^ x.2.1 * MvPolynomial.X 2 ^ x.2.2 |
        (x : ℕ × ℕ × ℕ) (_ : x ∉ D)} := by rfl

private lemma mem_monomialIdeal_iff {k : Type*} [CommRing k] {D : SolidYoungDiagram}
    {P : MvPolynomial (Fin 3) k} :
    P ∈ D.monomialIdeal k ↔ ∀ x ∈ D, P.coeff (vec3Equiv x) = 0 := by
  classical
  have hle_iff {x y : ℕ × ℕ × ℕ} : vec3Equiv x ≤ vec3Equiv y ↔ x ≤ y := by
    rw [Finsupp.le_def]
    exact ⟨fun h ↦ ⟨by simpa [vec3Equiv] using h 0, by simpa [vec3Equiv] using h 1,
      by simpa [vec3Equiv] using h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> simpa [vec3Equiv]⟩
  let J : Ideal (MvPolynomial (Fin 3) k) :=
    { carrier := {Q | ∀ x ∈ D, Q.coeff (vec3Equiv x) = 0}, zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun {p q} hp hq x hx ↦ by simp [hp x hx, hq x hx]
      smul_mem' := fun _ {q} hq x hx ↦ by
        rw [smul_eq_mul, MvPolynomial.coeff_mul]; refine Finset.sum_eq_zero fun uv huv ↦ ?_
        have hle : uv.2 ≤ vec3Equiv x := Finset.mem_antidiagonal.mp huv ▸ le_add_self
        obtain ⟨y, hy⟩ := vec3Equiv.surjective uv.2; rw [← hy] at hle ⊢
        rw [hq y (D.isLowerSet (hle_iff.mp hle) hx), mul_zero] }
  refine ⟨fun hP ↦ ?_, fun hP ↦ ?_⟩
  · have hle : D.monomialIdeal k ≤ J := Ideal.span_le.mpr fun _ ⟨x, hxnot, hrfl⟩ y hy ↦ by
      subst hrfl; rw [monom3_eq_monomial, MvPolynomial.coeff_monomial]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (vec3Equiv.injective h ▸ hy) hxnot
    exact hle hP
  · rw [P.as_sum]; refine Ideal.sum_mem _ fun d hd ↦ ?_
    obtain ⟨x, rfl⟩ := vec3Equiv.surjective d
    have hxnot : x ∉ D := fun hx ↦ MvPolynomial.mem_support_iff.mp hd (hP x hx)
    rw [show MvPolynomial.monomial (vec3Equiv x) (P.coeff (vec3Equiv x)) =
        MvPolynomial.C (P.coeff (vec3Equiv x)) *
          (MvPolynomial.X 0 ^ x.1 * MvPolynomial.X 1 ^ x.2.1 * MvPolynomial.X 2 ^ x.2.2) by
      rw [monom3_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨x, hxnot, rfl⟩)

private noncomputable def quotientLinearEquivFun (k : Type*) [Field k] (D : SolidYoungDiagram) :
    (MvPolynomial (Fin 3) k ⧸ D.monomialIdeal k) ≃ₗ[k] (D.cells → k) := by
  let proj : MvPolynomial (Fin 3) k →ₗ[k] (D.cells → k) :=
    ⟨⟨fun P x ↦ P.coeff (vec3Equiv x.val), fun _ _ ↦ by ext x; simp⟩, fun _ _ ↦ by ext x; simp⟩
  let inv : (D.cells → k) →ₗ[k] (MvPolynomial (Fin 3) k ⧸ D.monomialIdeal k) :=
    ⟨⟨fun f ↦ Ideal.Quotient.mk (D.monomialIdeal k)
        (∑ x : D.cells, f x • MvPolynomial.monomial (vec3Equiv x.val) (1 : k)),
      fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]⟩, fun r f ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [← Ideal.Quotient.mkₐ_eq_mk k, ← map_smul, Finset.smul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_smul _ _ _⟩
  refine LinearEquiv.ofLinearMap
    (Submodule.liftQ ((D.monomialIdeal k).restrictScalars k) proj fun P hP ↦ by
      ext x; exact mem_monomialIdeal_iff.mp hP x.val x.property)
    inv (LinearMap.ext fun f ↦ ?_) (LinearMap.ext fun q ↦ ?_)
  · ext y; change (∑ x : D.cells, f x • MvPolynomial.monomial (vec3Equiv x.val) (1 : k)).coeff
      (vec3Equiv y.val) = f y
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single y]
    · simp
    · intro x _ hxy; simp [MvPolynomial.coeff_monomial, hxy.symm]
    · exact fun h ↦ absurd (Finset.mem_univ y) h
  · obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk (D.monomialIdeal k)
      (∑ x : D.cells, P.coeff (vec3Equiv x.val) • MvPolynomial.monomial (vec3Equiv x.val) 1) =
        Ideal.Quotient.mk (D.monomialIdeal k) P
    rw [eq_comm, Ideal.Quotient.eq, mem_monomialIdeal_iff]; intro x hx
    rw [AddMonoidAlgebra.coeff_sub_apply, MvPolynomial.coeff_sum, Finset.sum_eq_single ⟨x, hx⟩]
    · simp
    · intro y _ hne
      simp [MvPolynomial.coeff_monomial, show x ≠ y.val from fun h ↦ hne (Subtype.ext h.symm)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Explicit standard-monomial $k$-basis $\{[X_0^i X_1^j X_2^m]\}_{(i, j, m) \in D}$ of
$k[X_0, X_1, X_2] / I_D$. -/
noncomputable def quotientBasis (k : Type*) [Field k] (D : SolidYoungDiagram) :
    Module.Basis D.cells k (MvPolynomial (Fin 3) k ⧸ D.monomialIdeal k) :=
  (Pi.basisFun k D.cells).map (quotientLinearEquivFun k D).symm

/-- Evaluation of `SolidYoungDiagram.quotientBasis k D` on a cell `x ∈ D.cells`. -/
@[simp] theorem quotientBasis_apply (k : Type*) [Field k] (D : SolidYoungDiagram) (x : D.cells) :
    D.quotientBasis k x = Ideal.Quotient.mk (D.monomialIdeal k)
      (MvPolynomial.X 0 ^ x.val.1 * MvPolynomial.X 1 ^ x.val.2.1 *
        MvPolynomial.X 2 ^ x.val.2.2) := by
  classical
  simp only [quotientBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change Ideal.Quotient.mk (D.monomialIdeal k)
    (∑ y : D.cells, (Pi.single (M := fun _ : D.cells ↦ k) x 1 y) •
      MvPolynomial.monomial (vec3Equiv y.val) (1 : k)) = _
  rw [Finset.sum_eq_single x]
  · simp [monom3_eq_monomial]
  · intro y _ hyx; simp [Pi.single_eq_of_ne hyx]
  · exact fun h ↦ absurd (Finset.mem_univ x) h

/-- **Colength formula**: $\dim_k(k[X_0, X_1, X_2] / I_D) = |D|$. -/
theorem finrank_quotient_monomialIdeal (k : Type*) [Field k] (D : SolidYoungDiagram) :
    Module.finrank k (MvPolynomial (Fin 3) k ⧸ D.monomialIdeal k) = D.volume := by
  rw [Module.finrank_eq_card_basis (D.quotientBasis k), Fintype.card_coe, volume]

/-- Over a field $k$, the assignment $D \mapsto I_D$ is injective on $3$-dimensional Young
diagrams. -/
theorem monomialIdeal_injective (k : Type*) [Field k] :
    Function.Injective (monomialIdeal k) := by
  intro D₁ D₂ h; refine SetLike.ext fun x ↦ ?_
  have hmem (D : SolidYoungDiagram) :
      x ∈ D ↔ MvPolynomial.monomial (vec3Equiv x) (1 : k) ∉ D.monomialIdeal k := by
    rw [mem_monomialIdeal_iff]
    exact ⟨fun hx hall ↦ one_ne_zero (by
        have h1 := hall x hx
        rwa [MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne] at h1),
      fun hnot ↦ by
        by_contra hxnot; exact hnot fun y hy ↦ by
          have hne : vec3Equiv y ≠ vec3Equiv x := fun he ↦ hxnot (vec3Equiv.injective he ▸ hy)
          rw [MvPolynomial.coeff_monomial, ite_eq_right hne]⟩
  rw [hmem D₁, hmem D₂, h]
end SolidYoungDiagram

/-! ### Okounkov--Reshetikhin--Vafa diagonal slicing bijection -/

namespace PlanePartition
private lemma support_row_bound (π : PlanePartition) :
    ∃ N : ℕ, ∀ i j : ℕ, (N ≤ i ∨ N ≤ j) → π i j = 0 := by
  classical
  refine ⟨(π.support.sup fun p ↦ max p.1 p.2) + 1, fun i j hij ↦ ?_⟩
  by_contra hne; have hm : (i, j) ∈ π.support := mem_support.mpr hne
  have hle : max i j ≤ _ := Finset.le_sup (f := fun p : ℕ × ℕ ↦ max p.1 p.2) hm; omega

/-- Row lengths of the $d$-th anti-diagonal slice $\lambda^{(d)}(\pi)$ ($d \in \mathbb{Z}$):
$\pi(r, r + |d|)$ for $d \ge 0$ and $\pi(r + |-d|, r)$ for $d < 0$. -/
def diagRowLen (π : PlanePartition) (d : ℤ) (r : ℕ) : ℕ :=
  if 0 ≤ d then π r (r + d.natAbs) else π (r + (-d).natAbs) r

private lemma antitone_diagRowLen (π : PlanePartition) (d : ℤ) :
    Antitone (π.diagRowLen d) := fun _ _ hr ↦ by
  simp only [diagRowLen]; split_ifs
  · exact π.antitone hr (Nat.add_le_add_right hr _)
  · exact π.antitone (Nat.add_le_add_right hr _) hr

/-- The $2$-dimensional Young diagram $\lambda^{(d)}(\pi)$ along anti-diagonal $j - i = d$. -/
noncomputable def diagSlice (π : PlanePartition) (d : ℤ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun r : Fin (support_row_bound π).choose ↦ π.diagRowLen d r)
    (fun _ _ hr ↦ antitone_diagRowLen π d hr)

/-- The $r$-th row length of `π.diagSlice d` equals `π.diagRowLen d r`. -/
@[simp, grind =] theorem rowLen_diagSlice (π : PlanePartition) (d : ℤ) (r : ℕ) :
    (π.diagSlice d).rowLen r = π.diagRowLen d r := by
  dsimp only [diagSlice]
  set N := (support_row_bound π).choose; have hN := (support_row_bound π).choose_spec
  by_cases hr : r < N
  · exact YoungDiagram.rowLen_ofRowLensFin _ (fun _ _ h ↦ antitone_diagRowLen π d h) ⟨r, hr⟩
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _
      (fun _ _ h ↦ antitone_diagRowLen π d h) (not_lt.mp hr), diagRowLen]
    split_ifs
    · exact (hN r (r + d.natAbs) (Or.inl (not_lt.mp hr))).symm
    · exact (hN (r + (-d).natAbs) r (Or.inr (not_lt.mp hr))).symm

/-- Predicate characterizing finitely supported $\mathbb{Z}$-indexed families of Young diagrams
satisfying the outward Okounkov--Reshetikhin--Vafa interlacing relations
$\lambda^{(d + 1)} \prec \lambda^{(d)}$ ($d \ge 0$) and
$\lambda^{(-(m + 1))} \prec \lambda^{(-m)}$ ($m \ge 0$). -/
def IsInterlacingDiagChain (Λ : ℤ → YoungDiagram) : Prop :=
  {d : ℤ | Λ d ≠ ⊥}.Finite ∧
    (∀ d : ℕ, YoungDiagram.InterlacedBy (Λ d) (Λ (d + 1))) ∧
    (∀ m : ℕ, YoungDiagram.InterlacedBy (Λ (-(m : ℤ))) (Λ (-((m + 1 : ℕ) : ℤ))))

/-- Characterization of `PlanePartition.IsInterlacingDiagChain` by finite support and outward
interlacing along non-negative and non-positive diagonals. -/
@[grind =] theorem isInterlacingDiagChain_iff {Λ : ℤ → YoungDiagram} :
    IsInterlacingDiagChain Λ ↔
      {d : ℤ | Λ d ≠ ⊥}.Finite ∧
        (∀ d : ℕ, YoungDiagram.InterlacedBy (Λ d) (Λ (d + 1))) ∧
        (∀ m : ℕ, YoungDiagram.InterlacedBy (Λ (-(m : ℤ))) (Λ (-((m + 1 : ℕ) : ℤ)))) := Iff.rfl

/-- Every plane partition's diagonal slices form a finitely supported outward-interlacing chain. -/
theorem isInterlacingDiagChain_diagSlice (π : PlanePartition) :
    IsInterlacingDiagChain π.diagSlice := by
  obtain ⟨N, hN⟩ := support_row_bound π
  let B : Finset ℤ := (Finset.range (N + 1)).image (fun k : ℕ ↦ (k : ℤ)) ∪
    (Finset.range (N + 1)).image (fun k : ℕ ↦ -(k : ℤ))
  refine ⟨B.finite_toSet.subset ?_, fun d ↦ ?_, fun m ↦ ?_⟩
  · intro d hd; simp only [Set.mem_ofPred_eq] at hd
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    by_cases hd0 : 0 ≤ d
    · left; refine ⟨d.natAbs, Finset.mem_range.mpr ?_, by omega⟩
      by_contra hge; exact hd (YoungDiagram.rowLen_injective (funext fun r ↦ by
        rw [rowLen_diagSlice, YoungDiagram.rowLen_bot, diagRowLen,
          ite_eq_left_iff.mpr fun hn ↦ absurd hd0 hn]
        exact hN r (r + d.natAbs) (Or.inr (by omega))))
    · right; refine ⟨(-d).natAbs, Finset.mem_range.mpr ?_, by omega⟩
      by_contra hge; exact hd (YoungDiagram.rowLen_injective (funext fun r ↦ by
        rw [rowLen_diagSlice, YoungDiagram.rowLen_bot, diagRowLen,
          ite_eq_right_iff.mpr fun hp ↦ absurd hp hd0]
        exact hN (r + (-d).natAbs) r (Or.inl (by omega))))
  · rw [YoungDiagram.interlacedBy_iff]; intro r; simp only [rowLen_diagSlice, diagRowLen]
    have ha2 : (((d : ℤ) + 1)).natAbs = d + 1 := by exact_mod_cast Int.natAbs_natCast (d + 1)
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd (Int.natCast_nonneg d) hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd (by omega : (0 : ℤ) ≤ (d : ℤ) + 1) hn,
      Int.natAbs_natCast, ha2, show r + 1 + d = r + (d + 1) by omega]
    exact ⟨π.antitone (Nat.le_succ r) le_rfl, π.antitone le_rfl (by omega)⟩
  · rw [YoungDiagram.interlacedBy_iff]; intro r; simp only [rowLen_diagSlice, diagRowLen]
    rcases m with _ | m
    · simp only [Nat.cast_zero, neg_zero, le_refl, ↓reduceIte, Int.natAbs_zero, add_zero,
        Nat.zero_add, Nat.cast_one]
      rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp (by decide : ¬ (0 : ℤ) ≤ -1)]
      simp only [neg_neg, Int.natAbs_one]
      exact ⟨π.antitone le_rfl (Nat.le_succ r), π.antitone (Nat.le_succ r) le_rfl⟩
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp (by omega : ¬ (0 : ℤ) ≤ -((m + 1 : ℕ) : ℤ)),
        ite_eq_right_iff.mpr fun hp ↦ absurd hp (by omega : ¬ (0 : ℤ) ≤ -((m + 2 : ℕ) : ℤ))]
      simp only [neg_neg, Int.natAbs_natCast]; rw [show r + 1 + (m + 1) = r + (m + 2) by omega]
      exact ⟨π.antitone le_rfl (Nat.le_succ r), π.antitone (by omega) le_rfl⟩

private def diagPair : (ℕ × ℕ) ≃ (ℤ × ℕ) where
  toFun q := ((q.2 : ℤ) - (q.1 : ℤ), min q.1 q.2)
  invFun p := if 0 ≤ p.1 then (p.2, p.2 + p.1.natAbs) else (p.2 + (-p.1).natAbs, p.2)
  left_inv := fun ⟨i, j⟩ ↦ by
    dsimp only; split_ifs with h0
    · have hij : i ≤ j := by omega
      ext <;> simp [Nat.min_eq_left hij]; omega
    · have hij : j ≤ i := by omega
      ext <;> simp [Nat.min_eq_right hij]; omega
  right_inv := fun ⟨d, r⟩ ↦ by
    dsimp only; split_ifs with hd
    · exact Prod.ext (by omega) (Nat.min_eq_left (Nat.le_add_right r _))
    · exact Prod.ext (by omega) (Nat.min_eq_right (Nat.le_add_right r _))

/-- Reconstruct a plane partition from an interlacing chain via
$\pi(i, j) = \lambda^{(j - i)}_{\min(i, j)}$. -/
def ofDiagChain (Λ : ℤ → YoungDiagram) (hΛ : IsInterlacingDiagChain Λ) : PlanePartition where
  entry i j := (Λ ((j : ℤ) - (i : ℤ))).rowLen (min i j)
  antitone := by
    have step_j (i j : ℕ) : (Λ (((j + 1 : ℕ) : ℤ) - (i : ℤ))).rowLen (min i (j + 1)) ≤
        (Λ ((j : ℤ) - (i : ℤ))).rowLen (min i j) := by
      by_cases hij : i ≤ j
      · rw [Nat.min_eq_left hij, Nat.min_eq_left (by omega : i ≤ j + 1),
          show ((j : ℤ) - (i : ℤ)) = ((j - i : ℕ) : ℤ) by omega,
          show (((j + 1 : ℕ) : ℤ) - (i : ℤ)) = ((j - i : ℕ) : ℤ) + 1 by omega]
        exact ((YoungDiagram.interlacedBy_iff.mp (hΛ.2.1 (j - i))) i).2
      · rw [Nat.min_eq_right (by omega : j ≤ i), Nat.min_eq_right (by omega : j + 1 ≤ i),
          show ((j : ℤ) - (i : ℤ)) = -(((i - 1 - j) + 1 : ℕ) : ℤ) by omega,
          show (((j + 1 : ℕ) : ℤ) - (i : ℤ)) = -((i - 1 - j : ℕ) : ℤ) by omega]
        exact ((YoungDiagram.interlacedBy_iff.mp (hΛ.2.2 (i - 1 - j))) j).1
    have step_i (i j : ℕ) : (Λ ((j : ℤ) - ((i + 1 : ℕ) : ℤ))).rowLen (min (i + 1) j) ≤
        (Λ ((j : ℤ) - (i : ℤ))).rowLen (min i j) := by
      by_cases hij : j ≤ i
      · rw [Nat.min_eq_right hij, Nat.min_eq_right (by omega : j ≤ i + 1),
          show ((j : ℤ) - (i : ℤ)) = -((i - j : ℕ) : ℤ) by omega,
          show ((j : ℤ) - ((i + 1 : ℕ) : ℤ)) = -(((i - j) + 1 : ℕ) : ℤ) by omega]
        exact ((YoungDiagram.interlacedBy_iff.mp (hΛ.2.2 (i - j))) j).2
      · rw [Nat.min_eq_left (by omega : i ≤ j), Nat.min_eq_left (by omega : i + 1 ≤ j),
          show ((j : ℤ) - ((i + 1 : ℕ) : ℤ)) = ((j - 1 - i : ℕ) : ℤ) by omega,
          show ((j : ℤ) - (i : ℤ)) = ((j - 1 - i : ℕ) : ℤ) + 1 by omega]
        exact ((YoungDiagram.interlacedBy_iff.mp (hΛ.2.1 (j - 1 - i))) i).1
    have anti_j (i : ℕ) : Antitone (fun (j : ℕ) ↦ (Λ ((j : ℤ) - (i : ℤ))).rowLen (min i j)) :=
      antitone_nat_of_succ_le (step_j i)
    have anti_i (j : ℕ) : Antitone (fun (i : ℕ) ↦ (Λ ((j : ℤ) - (i : ℤ))).rowLen (min i j)) :=
      antitone_nat_of_succ_le (fun i ↦ step_i i j)
    exact fun _ i₂ j₁ _ hi hj ↦ (anti_j i₂ hj).trans (anti_i j₁ hi)
  finite_support := by
    classical
    let S := hΛ.1.toFinset; let M := S.sup fun d ↦ (Λ d).colLen 0
    refine ((S ×ˢ Finset.range M).map diagPair.symm.toEmbedding).finite_toSet.subset ?_
    rintro ⟨i, j⟩ hij; simp only [Set.mem_ofPred_eq] at hij
    have hd : (j : ℤ) - (i : ℤ) ∈ S := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      intro hbot; rw [hbot, YoungDiagram.rowLen_bot] at hij; exact hij rfl
    have hltM : min i j < M := lt_of_lt_of_le
      (YoungDiagram.lt_colLen_zero_of_mem
        (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hij)))
      (Finset.le_sup (f := fun d ↦ (Λ d).colLen 0) hd)
    exact Finset.mem_coe.mpr (Finset.mem_map_equiv.mpr
      (Finset.mem_product.mpr ⟨hd, Finset.mem_range.mpr hltM⟩))

/-- **Okounkov--Reshetikhin--Vafa diagonal slicing bijection** between plane partitions and
finitely supported outward-interlacing chains of $2$-dimensional Young diagrams. -/
noncomputable def diagSliceEquiv :
    PlanePartition ≃ {Λ : ℤ → YoungDiagram // IsInterlacingDiagChain Λ} where
  toFun π := ⟨π.diagSlice, π.isInterlacingDiagChain_diagSlice⟩
  invFun Λ := ofDiagChain Λ.val Λ.property
  left_inv π := ext_iff_apply.mpr fun i j ↦ by
    change (π.diagSlice ((j : ℤ) - (i : ℤ))).rowLen (min i j) = π i j
    rw [rowLen_diagSlice, diagRowLen]; split_ifs with h0
    · rw [Nat.min_eq_left (by omega : i ≤ j), show i + ((j : ℤ) - (i : ℤ)).natAbs = j by omega]
    · rw [Nat.min_eq_right (by omega : j ≤ i), show j + (-((j : ℤ) - (i : ℤ))).natAbs = i by omega]
  right_inv Λ := Subtype.ext (funext fun d ↦ YoungDiagram.rowLen_injective (funext fun r ↦ by
    rw [rowLen_diagSlice, diagRowLen]; split_ifs with hd
    · change (Λ.val (((r + d.natAbs : ℕ) : ℤ) - (r : ℤ))).rowLen (min r (r + d.natAbs)) = _
      rw [show (((r + d.natAbs : ℕ) : ℤ) - (r : ℤ)) = d by omega,
        Nat.min_eq_left (Nat.le_add_right r _)]
    · change (Λ.val ((r : ℤ) - ((r + (-d).natAbs : ℕ) : ℤ))).rowLen (min (r + (-d).natAbs) r) = _
      rw [show ((r : ℤ) - ((r + (-d).natAbs : ℕ) : ℤ)) = d by omega,
        Nat.min_eq_right (Nat.le_add_right r _)]))

/-- Forward evaluation of `PlanePartition.diagSliceEquiv` on diagonal index `d`. -/
@[simp] theorem diagSliceEquiv_apply (π : PlanePartition) (d : ℤ) :
    (diagSliceEquiv π).val d = π.diagSlice d := by rfl

/-- Inverse evaluation of `PlanePartition.diagSliceEquiv` at entry `(i, j)`. -/
@[simp] theorem diagSliceEquiv_symm_apply
    (Λ : {Λ : ℤ → YoungDiagram // IsInterlacingDiagChain Λ}) (i j : ℕ) :
    diagSliceEquiv.symm Λ i j = (Λ.val ((j : ℤ) - (i : ℤ))).rowLen (min i j) := by rfl

/-- Finiteness of the set of non-empty diagonal slices of a plane partition. -/
theorem finite_diagSlice_support (π : PlanePartition) : {d : ℤ | π.diagSlice d ≠ ⊥}.Finite :=
  π.isInterlacingDiagChain_diagSlice.1

/-- Volume preservation of diagonal slicing over the finite support of $\lambda^{(\bullet)}(\pi)$.
-/
theorem volume_eq_sum_card_diagSlice (π : PlanePartition) :
    π.volume = ∑ d ∈ π.finite_diagSlice_support.toFinset, (π.diagSlice d).card := by
  classical
  set S := π.finite_diagSlice_support.toFinset; obtain ⟨N, hN⟩ := support_row_bound π
  have hcol (d : ℤ) : (π.diagSlice d).colLen 0 ≤ N := by
    by_contra hlt
    have hm := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (not_le.mp hlt))
    rw [rowLen_diagSlice, diagRowLen] at hm; split_ifs at hm
    · exact absurd (hN N (N + d.natAbs) (Or.inl le_rfl) ▸ hm) (Nat.not_lt_zero 0)
    · exact absurd (hN (N + (-d).natAbs) N (Or.inr le_rfl) ▸ hm) (Nat.not_lt_zero 0)
  rw [Finset.sum_congr rfl (fun d (_ : d ∈ S) ↦ YoungDiagram.card_eq_sum_range_rowLen _ (hcol d)),
    ← Finset.sum_product', volume]
  have hsub : π.support ⊆ (S ×ˢ Finset.range N).map diagPair.symm.toEmbedding := by
    rintro ⟨i, j⟩ hij; have hne := mem_support.mp hij
    have hijN : i < N ∧ j < N := by by_contra h; exact hne (hN i j (by omega))
    have hdS : (j : ℤ) - (i : ℤ) ∈ S := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; intro hbot
      have h0 : (π.diagSlice ((j : ℤ) - (i : ℤ))).rowLen (min i j) = 0 := by
        rw [hbot, YoungDiagram.rowLen_bot]
      exact hne ((congrArg (fun q : PlanePartition ↦ q i j)
        (diagSliceEquiv.left_inv π)).symm.trans h0)
    exact Finset.mem_map_equiv.mpr
      (Finset.mem_product.mpr ⟨hdS, Finset.mem_range.mpr (by change min i j < N; omega)⟩)
  rw [Finset.sum_subset hsub (fun _ _ hnot ↦ by by_contra hne; exact hnot (mem_support.mpr hne)),
    Finset.sum_map]
  refine Finset.sum_congr rfl fun ⟨d, r⟩ _ ↦ ?_
  rw [rowLen_diagSlice, diagRowLen, Equiv.coe_toEmbedding]
  simp only [diagPair, Equiv.coe_fn_symm_mk]; split_ifs <;> rfl

/-- **Volume preservation** of diagonal slicing as a `finsum` over $\mathbb{Z}$:
$|\pi| = \sum_{d \in \mathbb{Z}} |\lambda^{(d)}(\pi)|$. -/
theorem volume_eq_finsum_card_diagSlice (π : PlanePartition) :
    π.volume = ∑ᶠ d : ℤ, (π.diagSlice d).card := by
  have hfin : (Function.support fun d : ℤ ↦ (π.diagSlice d).card).Finite :=
    π.finite_diagSlice_support.subset fun d hd hbot ↦ by
      rw [Function.mem_support] at hd; exact hd (by rw [hbot]; rfl)
  rw [volume_eq_sum_card_diagSlice, finsum_eq_sum (fun d : ℤ ↦ (π.diagSlice d).card) hfin]
  refine (Finset.sum_subset (fun d hd ↦ ?_) fun d _ hnot ↦ ?_).symm
  · rw [Set.Finite.mem_toFinset, Function.mem_support] at hd
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact fun hbot ↦ hd (by rw [hbot]; rfl)
  · rw [Set.Finite.mem_toFinset, Function.mem_support] at hnot; by_contra hne; exact hnot hne

/-- Positive witness for `PlanePartition.IsInterlacingDiagChain`: the diagonal slice chain of
`unitPart` has nonempty `0`-th slice and satisfies the outward interlacing relations. -/
theorem exists_nontrivial_isInterlacingDiagChain :
    ∃ Λ : ℤ → YoungDiagram, Λ 0 ≠ ⊥ ∧ IsInterlacingDiagChain Λ :=
  ⟨unitPart.diagSlice, fun hbot ↦ by
    have h0 := congrArg (fun D : YoungDiagram ↦ D.rowLen 0) hbot
    simp [rowLen_diagSlice, diagRowLen, unitPart] at h0,
    isInterlacingDiagChain_diagSlice unitPart⟩

/-- Negative witness for `PlanePartition.IsInterlacingDiagChain`: the constant nonzero diagonal
chain `fun _ ↦ unitPart.diagSlice 0` has infinite support, so it is not an interlacing diagonal
chain. -/
theorem exists_nontrivial_not_isInterlacingDiagChain :
    ∃ Λ : ℤ → YoungDiagram, Λ 0 ≠ ⊥ ∧ ¬ IsInterlacingDiagChain Λ := by
  have hne : unitPart.diagSlice 0 ≠ ⊥ := fun hbot ↦ by
    have h0 := congrArg (fun D : YoungDiagram ↦ D.rowLen 0) hbot
    simp [rowLen_diagSlice, diagRowLen, unitPart] at h0
  refine ⟨fun _ ↦ unitPart.diagSlice 0, hne, fun hchain ↦ ?_⟩
  have huniv : {d : ℤ | unitPart.diagSlice 0 ≠ ⊥} = Set.univ := by
    ext d; simp [hne]
  exact Set.infinite_univ (huniv ▸ hchain.1)
end PlanePartition

/-! ### Rectangular semistandard tableau bijection and MacMahon's box and series theorems -/

namespace BoxPlanePartition
/-- Forward map $T_\pi(i, j) = \pi(a - 1 - i, b - 1 - j) + i$ from $\mathrm{PP}(a, b, c)$ to
$\mathrm{SSYT}_{a + c}(\mathrm{rect}(a, b))$. -/
def toBoundedSSYT (a b c : ℕ) (π : BoxPlanePartition a b c) :
    TauCeti.BoundedSSYT (a + c) (YoungDiagram.BoxDiagram.boxTop a b).val :=
  ⟨{ entry := fun i j ↦ if i < a ∧ j < b then π.val (a - 1 - i) (b - 1 - j) + i else 0
     row_weak' := fun {i j₁ j₂} hj hcell ↦ by
       obtain ⟨hi, hj₂⟩ := YoungDiagram.BoxDiagram.mem_boxTop_iff.mp hcell
       simp only [hi, hj.trans hj₂, hj₂, and_self, ↓reduceIte]
       exact Nat.add_le_add_right (π.val.antitone le_rfl (by omega)) i
     col_strict' := fun {i₁ i₂ j} hi hcell ↦ by
       obtain ⟨hi₂, hj⟩ := YoungDiagram.BoxDiagram.mem_boxTop_iff.mp hcell
       simp only [hi.trans hi₂, hi₂, hj, and_self, ↓reduceIte]
       have hle : π.val (a - 1 - i₁) (b - 1 - j) ≤ π.val (a - 1 - i₂) (b - 1 - j) :=
         π.val.antitone (by omega) le_rfl
       omega
     zeros' := fun {_ _} hnot ↦ by
       rw [YoungDiagram.BoxDiagram.mem_boxTop_iff] at hnot
       exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot },
   fun i j hcell ↦ by
     obtain ⟨hi, hj⟩ := YoungDiagram.BoxDiagram.mem_boxTop_iff.mp hcell
     change (if i < a ∧ j < b then π.val (a - 1 - i) (b - 1 - j) + i else 0) < a + c
     simp only [hi, hj, and_self, ↓reduceIte]
     have hle := π.property.1 (a - 1 - i) (b - 1 - j); omega⟩

private lemma ssyt_sub_row_mono {a b c : ℕ}
    (T : TauCeti.BoundedSSYT (a + c) (YoungDiagram.BoxDiagram.boxTop a b).val)
    {r₁ r₂ col : ℕ} (hr : r₁ ≤ r₂) (hr₂ : r₂ < a) (hcol : col < b) :
    T.val r₁ col - r₁ ≤ T.val r₂ col - r₂ := by
  induction hr with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hm : m < a := Nat.lt_of_succ_lt hr₂
    have hst := T.val.col_strict (Nat.lt_succ_self m)
      (YoungDiagram.BoxDiagram.mem_boxTop_iff.mpr ⟨hr₂, hcol⟩)
    have hge := SemistandardYoungTableau.le_entry T.val
      (YoungDiagram.BoxDiagram.mem_boxTop_iff.mpr ⟨hm, hcol⟩)
    exact (ih hm).trans (by omega)

/-- Inverse map $\pi_T(u, v) = T(a - 1 - u, b - 1 - v) - (a - 1 - u)$ from
$\mathrm{SSYT}_{a + c}(\mathrm{rect}(a, b))$ to $\mathrm{PP}(a, b, c)$. -/
def ofBoundedSSYT (a b c : ℕ)
    (T : TauCeti.BoundedSSYT (a + c) (YoungDiagram.BoxDiagram.boxTop a b).val) :
    BoxPlanePartition a b c :=
  ⟨{ entry := fun u v ↦ if u < a ∧ v < b then T.val (a - 1 - u) (b - 1 - v) - (a - 1 - u) else 0
     antitone := fun u₁ u₂ v₁ v₂ hu hv ↦ by
       by_cases h₂ : u₂ < a ∧ v₂ < b
       · simp only [show u₁ < a ∧ v₁ < b from ⟨hu.trans_lt h₂.1, hv.trans_lt h₂.2⟩, h₂, and_self,
           ↓reduceIte]
         have hcell : (a - 1 - u₂, b - 1 - v₁) ∈ (YoungDiagram.BoxDiagram.boxTop a b).val :=
           YoungDiagram.BoxDiagram.mem_boxTop_iff.mpr ⟨by omega, by omega⟩
         have hrow := T.val.row_weak_of_le (by omega : b - 1 - v₂ ≤ b - 1 - v₁) hcell
         exact (Nat.sub_le_sub_right hrow _).trans
           (ssyt_sub_row_mono T (by omega) (by omega) (by omega))
       · simp only [h₂, ↓reduceIte, Nat.zero_le]
     finite_support := ((Finset.range a ×ˢ Finset.range b).finite_toSet).subset fun ⟨_, _⟩ huv ↦ by
       simp only [Set.mem_ofPred_eq] at huv
       rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
       by_contra hnot; exact huv (ite_eq_right_iff.mpr fun h ↦ absurd h hnot) },
   ⟨fun u v ↦ by
      change (if u < a ∧ v < b then T.val (a - 1 - u) (b - 1 - v) - (a - 1 - u) else 0) ≤ c
      split_ifs with h
      · have hcell : (a - 1, b - 1 - v) ∈ (YoungDiagram.BoxDiagram.boxTop a b).val :=
          YoungDiagram.BoxDiagram.mem_boxTop_iff.mpr ⟨by omega, by omega⟩
        have h1 := ssyt_sub_row_mono T (r₁ := a - 1 - u) (r₂ := a - 1) (col := b - 1 - v)
          (by omega) (by omega) (by omega)
        have hlt := TauCeti.BoundedSSYT.entry_lt T hcell; omega
      · exact Nat.zero_le c,
    fun u v _ ↦ ite_eq_right_iff.mpr fun _ ↦ by omega⟩⟩

/-- **Bijection between $a \times b \times c$ box plane partitions and rectangular semistandard
Young tableaux** $\mathrm{SSYT}_{a + c}(\mathrm{rect}(a, b))$. -/
def equivBoundedSSYT (a b c : ℕ) :
    BoxPlanePartition a b c ≃
      TauCeti.BoundedSSYT (a + c) (YoungDiagram.BoxDiagram.boxTop a b).val where
  toFun := toBoundedSSYT a b c
  invFun := ofBoundedSSYT a b c
  left_inv π := Subtype.ext (PlanePartition.ext_iff_apply.mpr fun u v ↦ by
    change (if u < a ∧ v < b then
      (if a - 1 - u < a ∧ b - 1 - v < b then
        π.val (a - 1 - (a - 1 - u)) (b - 1 - (b - 1 - v)) + (a - 1 - u) else 0) - (a - 1 - u)
      else 0) = π.val u v
    by_cases h : u < a ∧ v < b
    · simp only [h, show a - 1 - u < a ∧ b - 1 - v < b from ⟨by omega, by omega⟩, and_self,
        ↓reduceIte, Nat.add_sub_cancel]
      rw [show a - 1 - (a - 1 - u) = u by omega, show b - 1 - (b - 1 - v) = v by omega]
    · simp only [h, ↓reduceIte]; exact (π.property.2 u v (by omega)).symm)
  right_inv T := Subtype.ext (SemistandardYoungTableau.ext fun i j ↦ by
    change (if i < a ∧ j < b then
      (if a - 1 - i < a ∧ b - 1 - j < b then
        T.val (a - 1 - (a - 1 - i)) (b - 1 - (b - 1 - j)) - (a - 1 - (a - 1 - i)) else 0) + i
      else 0) = T.val i j
    by_cases h : i < a ∧ j < b
    · simp only [h, show a - 1 - i < a ∧ b - 1 - j < b from ⟨by omega, by omega⟩, and_self,
        ↓reduceIte]
      rw [show a - 1 - (a - 1 - i) = i by omega, show b - 1 - (b - 1 - j) = j by omega]
      have hge := SemistandardYoungTableau.le_entry T.val
        (YoungDiagram.BoxDiagram.mem_boxTop_iff.mpr h)
      omega
    · simp only [h, ↓reduceIte]
      exact (T.val.zeros (by rwa [YoungDiagram.BoxDiagram.mem_boxTop_iff])).symm)

/-- Entry formula for the forward bijection `BoxPlanePartition.equivBoundedSSYT`. -/
@[simp, grind =] theorem equivBoundedSSYT_apply (a b c : ℕ) (π : BoxPlanePartition a b c)
    (i j : ℕ) : (equivBoundedSSYT a b c π).val i j =
      if i < a ∧ j < b then π.val (a - 1 - i) (b - 1 - j) + i else 0 := by rfl

/-- Entry formula for the inverse bijection `(BoxPlanePartition.equivBoundedSSYT a b c).symm`. -/
@[simp, grind =] theorem equivBoundedSSYT_symm_apply (a b c : ℕ)
    (T : TauCeti.BoundedSSYT (a + c) (YoungDiagram.BoxDiagram.boxTop a b).val) (u v : ℕ) :
    ((equivBoundedSSYT a b c).symm T).val u v =
      if u < a ∧ v < b then T.val (a - 1 - u) (b - 1 - v) - (a - 1 - u) else 0 := by rfl

/-- Finite enumeration of `BoxPlanePartition a b c` via `equivBoundedSSYT`. -/
noncomputable instance instFintype (a b c : ℕ) : Fintype (BoxPlanePartition a b c) :=
  Fintype.ofEquiv _ (equivBoundedSSYT a b c).symm

private lemma cells_boxTop (a b : ℕ) :
    (YoungDiagram.BoxDiagram.boxTop a b).val.cells = Finset.range a ×ˢ Finset.range b := by
  ext ⟨i, j⟩; simp [YoungDiagram.BoxDiagram.mem_boxTop_iff]

/-- **Entry-sum shift identity** (row-weight form): for every $\pi \in \mathrm{PP}(a, b, c)$,
$\sum_{k < a + c} k \cdot \mathrm{wt}_k(T_\pi) = |\pi| + b_{\mathrm{row}}(\mathrm{rect}(a, b))$. -/
theorem sum_mul_weight_equivBoundedSSYT_eq_add_rowWeight (a b c : ℕ)
    (π : BoxPlanePartition a b c) :
    ∑ k : Fin (a + c), (k : ℕ) * TauCeti.BoundedSSYT.weight (equivBoundedSSYT a b c π) k =
      π.val.volume + (YoungDiagram.BoxDiagram.boxTop a b).val.rowWeight := by
  have hsum_cells {N : ℕ} {μ : YoungDiagram} (T : TauCeti.BoundedSSYT N μ) :
      ∑ k : Fin N, (k : ℕ) * TauCeti.BoundedSSYT.weight T k = ∑ x ∈ μ.cells, T.val x.1 x.2 := by
    simp only [TauCeti.BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ k * (μ.cells.filter fun x ↦ T.val x.1 x.2 = k).card) N,
      ← Finset.sum_fiberwise_of_maps_to fun x hx ↦
        Finset.mem_range.mpr (TauCeti.BoundedSSYT.entry_lt T ((YoungDiagram.mem_cells x).mp hx))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_congr rfl (fun _ hx ↦ (Finset.mem_filter.mp hx).2 :
        ∀ x ∈ μ.cells.filter (fun x ↦ T.val x.1 x.2 = k), T.val x.1 x.2 = k),
      Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [hsum_cells, YoungDiagram.rowWeight_def, cells_boxTop, Finset.sum_product, Finset.sum_product]
  have hterm : ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, (equivBoundedSSYT a b c π).val i j =
      (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, π.val (a - 1 - i) (b - 1 - j)) +
        ∑ i ∈ Finset.range a, ∑ _ ∈ Finset.range b, i := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [equivBoundedSSYT_apply,
      ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨Finset.mem_range.mp hi, Finset.mem_range.mp hj⟩ hnot]
  rw [hterm]; congr 1
  rw [π.val.volume_eq_sum_range_of_fitsInBox π.property,
    ← Finset.sum_range_reflect (fun i ↦ ∑ j ∈ Finset.range b, π.val i j) a]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_range_reflect (fun j ↦ π.val (a - 1 - i) j) b

/-- **Entry-sum shift identity** (binomial form):
$\sum_{k < a + c} k \cdot \mathrm{wt}_k(T_\pi) = |\pi| + b \binom{a}{2}$. -/
theorem sum_mul_weight_equivBoundedSSYT (a b c : ℕ) (π : BoxPlanePartition a b c) :
    ∑ k : Fin (a + c), (k : ℕ) * TauCeti.BoundedSSYT.weight (equivBoundedSSYT a b c π) k =
      π.val.volume + b * a.choose 2 := by
  rw [sum_mul_weight_equivBoundedSSYT_eq_add_rowWeight,
    (YoungDiagram.BoxDiagram.boxTop a b).val.rowWeight_eq_sum_mul_rowLen
      (YoungDiagram.BoxDiagram.boxTop a b).colLen_zero_le]
  have hsum : ∑ i ∈ Finset.range a, i * (YoungDiagram.BoxDiagram.boxTop a b).val.rowLen i =
      (∑ i ∈ Finset.range a, i) * b := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [YoungDiagram.BoxDiagram.rowLen_boxTop,
      ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_range.mp hi) hnot]
  rw [hsum, Finset.sum_range_id, Nat.choose_two_right, Nat.mul_comm]

private lemma prod_hook_boxTop {M : Type*} [CommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ∏ x ∈ (YoungDiagram.BoxDiagram.boxTop a b).val.cells,
        f ((YoungDiagram.BoxDiagram.boxTop a b).val.hookLength x) =
      ∏ i ∈ Finset.range a, ∏ j ∈ Finset.range b, f (i + j + 1) := by
  have hcol (j : ℕ) (hj : j < b) : (YoungDiagram.BoxDiagram.boxTop a b).val.colLen j = a := by
    refine le_antisymm ((YoungDiagram.BoxDiagram.boxTop a b).colLen_le j) ?_
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact Nat.zero_le _
    · have hlt := YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.BoxDiagram.mem_boxTop_iff.mpr ⟨Nat.sub_lt ha Nat.one_pos, hj⟩)
      omega
  rw [cells_boxTop, Finset.prod_product,
    ← Finset.prod_range_reflect (fun i ↦ ∏ j ∈ Finset.range b, f (i + j + 1)) a]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hia := Finset.mem_range.mp hi
  rw [← Finset.prod_range_reflect (fun j ↦ f (a - 1 - i + j + 1)) b]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjb := Finset.mem_range.mp hj; congr 1
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def]
  dsimp only
  rw [YoungDiagram.BoxDiagram.rowLen_boxTop, ite_eq_left_iff.mpr fun hn ↦ absurd hia hn,
    hcol j hjb]; omega

private lemma prod_content_boxTop {M : Type*} [CommMonoid M] (a b c : ℕ) (f : ℕ → M) :
    ∏ x ∈ (YoungDiagram.BoxDiagram.boxTop a b).val.cells, f ((a + c) + x.2 - x.1) =
      ∏ i ∈ Finset.range a, ∏ j ∈ Finset.range b, f (i + j + c + 1) := by
  rw [cells_boxTop, Finset.prod_product,
    ← Finset.prod_range_reflect (fun i ↦ ∏ j ∈ Finset.range b, f (i + j + c + 1)) a]
  refine Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun _ _ ↦ ?_
  have := Finset.mem_range.mp hi; congr 1; omega

/-- **MacMahon's box volume-generating polynomial (double-product form)**: over any commutative
ring $R$, $(\sum_{\pi \in \mathrm{PP}(a, b, c)} q^{|\pi|}) \prod_{i < a} \prod_{j < b}
(1 - q^{i + j + 1}) = \prod_{i < a} \prod_{j < b} (1 - q^{i + j + c + 1})$. -/
theorem sum_pow_volume_mul_prod_one_sub {R : Type*} [CommRing R] (a b c : ℕ) (q : R) :
    (∑ π : BoxPlanePartition a b c, q ^ π.val.volume) *
        (∏ i ∈ Finset.range a, ∏ j ∈ Finset.range b, (1 - q ^ (i + j + 1))) =
      ∏ i ∈ Finset.range a, ∏ j ∈ Finset.range b, (1 - q ^ (i + j + c + 1)) := by
  have hcol : (YoungDiagram.BoxDiagram.boxTop a b).val.colLen 0 ≤ a + c :=
    (YoungDiagram.BoxDiagram.boxTop a b).colLen_zero_le.trans (Nat.le_add_right a c)
  set Xℤ : Polynomial ℤ := Polynomial.X
  have hschur : MvPolynomial.eval (fun k : Fin (a + c) ↦ Xℤ ^ (k : ℕ))
      (TauCeti.diagramSchurPoly (a + c) (Polynomial ℤ) (YoungDiagram.BoxDiagram.boxTop a b).val) =
      Xℤ ^ (YoungDiagram.BoxDiagram.boxTop a b).val.rowWeight *
        ∑ π : BoxPlanePartition a b c, Xℤ ^ π.val.volume := by
    rw [TauCeti.eval_diagramSchurPoly, ← (equivBoundedSSYT a b c).sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_; simp_rw [← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum, sum_mul_weight_equivBoundedSSYT_eq_add_rowWeight, pow_add,
      mul_comm]
  have hZ := TauCeti.eval_pow_diagramSchurPoly_mul_prod_one_sub_pow_hookLength hcol Xℤ
  rw [hschur, prod_hook_boxTop a b (fun m ↦ 1 - Xℤ ^ m),
    prod_content_boxTop a b c (fun m ↦ 1 - Xℤ ^ m), mul_assoc] at hZ
  have hcancel := mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) hZ
  simpa only [Xℤ, map_mul, map_sum, map_prod, map_sub, map_one, map_pow, Polynomial.aeval_X]
    using congrArg (Polynomial.aeval q : Polynomial ℤ →ₐ[ℤ] R) hcancel

private lemma card_boxPlanePartition_zero (a b : ℕ) :
    (Finset.univ : Finset (BoxPlanePartition a b 0)) =
      {⟨⊥, PlanePartition.fitsInBox_bot a b 0⟩} := by
  ext π; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  refine Subtype.ext (PlanePartition.ext_iff_apply.mpr fun i j ↦ ?_)
  have hle := π.property.1 i j; simp; omega

private lemma triple_prod_telescope {M : Type*} [CommMonoid M] (a b c : ℕ) (f : ℕ → M) {g : M}
    (hdbl : g * (∏ i ∈ Finset.range a, ∏ j ∈ Finset.range b, f (i + j + 1)) =
      ∏ i ∈ Finset.range a, ∏ j ∈ Finset.range b, f (i + j + (c + 1) + 1)) :
    g * (∏ i ∈ Finset.range a, ∏ j ∈ Finset.range b, ∏ k ∈ Finset.range (c + 1),
        f (i + j + k + 1)) =
      ∏ i ∈ Finset.range a, ∏ j ∈ Finset.range b, ∏ k ∈ Finset.range (c + 1),
        f (i + j + k + 2) := by
  have ht1 (i j : ℕ) : ∏ k ∈ Finset.range (c + 1), f (i + j + k + 1) =
      f (i + j + 1) * ∏ k ∈ Finset.range c, f (i + j + k + 2) := by
    rw [Finset.prod_range_succ', mul_comm, Nat.add_zero]
    exact congrArg (f (i + j + 1) * ·) (Finset.prod_congr rfl fun _ _ ↦ congrArg f (by omega))
  have ht2 (i j : ℕ) : ∏ k ∈ Finset.range (c + 1), f (i + j + k + 2) =
      f (i + j + (c + 1) + 1) * ∏ k ∈ Finset.range c, f (i + j + k + 2) := by
    rw [Finset.prod_range_succ, mul_comm]; exact congrArg (· * _) (congrArg f (by omega))
  simp_rw [ht1, ht2, Finset.prod_mul_distrib]; rw [← mul_assoc, hdbl]

/-- **MacMahon's box volume-generating polynomial (triple-product form)**: over any commutative
ring $R$, $(\sum_{\pi \in \mathrm{PP}(a, b, c)} q^{|\pi|}) \prod_{i < a} \prod_{j < b} \prod_{k < c}
(1 - q^{i + j + k + 1}) = \prod_{i < a} \prod_{j < b} \prod_{k < c} (1 - q^{i + j + k + 2})$. -/
theorem sum_pow_volume_mul_triple_prod_one_sub {R : Type*} [CommRing R] (a b c : ℕ) (q : R) :
    (∑ π : BoxPlanePartition a b c, q ^ π.val.volume) *
        (∏ i ∈ Finset.range a, ∏ j ∈ Finset.range b, ∏ k ∈ Finset.range c,
          (1 - q ^ (i + j + k + 1))) =
      ∏ i ∈ Finset.range a, ∏ j ∈ Finset.range b, ∏ k ∈ Finset.range c,
        (1 - q ^ (i + j + k + 2)) := by
  rcases c with _ | c
  · rw [card_boxPlanePartition_zero]; simp
  · exact triple_prod_telescope a b c (fun m ↦ 1 - q ^ m)
      (sum_pow_volume_mul_prod_one_sub a b (c + 1) q)

/-- **MacMahon's triple-hook box cardinality identity ($q = 1$)**:
$|\mathrm{PP}(a, b, c)| \cdot \prod_{i < a} \prod_{j < b} \prod_{k < c} (i + j + k + 1) =
\prod_{i < a} \prod_{j < b} \prod_{k < c} (i + j + k + 2)$. -/
theorem card_mul_triple_prod_eq (a b c : ℕ) :
    Fintype.card (BoxPlanePartition a b c) *
        (∏ i ∈ Finset.range a, ∏ j ∈ Finset.range b, ∏ k ∈ Finset.range c, (i + j + k + 1)) =
      ∏ i ∈ Finset.range a, ∏ j ∈ Finset.range b, ∏ k ∈ Finset.range c, (i + j + k + 2) := by
  rcases c with _ | c
  · rw [Fintype.card, card_boxPlanePartition_zero]; simp
  · refine triple_prod_telescope a b c (fun m : ℕ ↦ m) ?_
    have hcol : (YoungDiagram.BoxDiagram.boxTop a b).val.colLen 0 ≤ a + (c + 1) :=
      (YoungDiagram.BoxDiagram.boxTop a b).colLen_zero_le.trans (Nat.le_add_right a (c + 1))
    have hssyt := TauCeti.card_boundedSSYT_mul_prod_hookLength hcol
    have hcard : Fintype.card (BoxPlanePartition a b (c + 1)) =
        Nat.card (TauCeti.BoundedSSYT (a + (c + 1)) (YoungDiagram.BoxDiagram.boxTop a b).val) := by
      rw [← Nat.card_eq_fintype_card]; exact Nat.card_congr (equivBoundedSSYT a b (c + 1))
    rwa [← hcard, prod_hook_boxTop a b (fun m : ℕ ↦ m),
      prod_content_boxTop a b (c + 1) (fun m : ℕ ↦ m)] at hssyt
end BoxPlanePartition

/-! ### Unbounded plane-partition generating series and MacMahon's infinite product -/

namespace PlanePartition
private lemma not_le_volume_of_ray {N : ℕ} {π : PlanePartition} (hvol : π.volume ≤ N)
    (emb : ℕ ↪ ℕ × ℕ) (hpos : ∀ r ≤ N, 0 < π (emb r).1 (emb r).2) : False := by
  have hsub : (Finset.range (N + 1)).map emb ⊆ π.support := fun p hp ↦ by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hp
    exact mem_support.mpr (hpos r (Nat.le_of_lt_succ (Finset.mem_range.mp hr))).ne'
  have hsum : N + 1 ≤ π.volume :=
    calc N + 1 = ∑ _ ∈ (Finset.range (N + 1)).map emb, 1 := by simp
      _ ≤ ∑ p ∈ (Finset.range (N + 1)).map emb, π p.1 p.2 :=
        Finset.sum_le_sum fun p hp ↦ Nat.pos_of_ne_zero (mem_support.mp (hsub hp))
      _ ≤ ∑ p ∈ π.support, π p.1 p.2 := Finset.sum_le_sum_of_subset hsub
  omega

/-- Every plane partition of volume $\le N$ fits inside the $N \times N \times N$ box. -/
theorem fitsInBox_of_volume_le {N : ℕ} {π : PlanePartition} (hvol : π.volume ≤ N) :
    π.FitsInBox N N N := by
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩
  · by_cases h0 : π i j = 0
    · omega
    · have hm : (i, j) ∈ π.support := mem_support.mpr h0
      exact (Finset.single_le_sum (f := fun p : ℕ × ℕ ↦ π p.1 p.2)
        (fun _ _ ↦ Nat.zero_le _) hm).trans hvol
  · by_contra hne; rcases hij with hi | hj
    · exact not_le_volume_of_ray hvol ⟨fun r ↦ (r, j), fun _ _ h ↦ by injection h⟩ fun r hr ↦
        lt_of_lt_of_le (Nat.pos_of_ne_zero hne) (π.antitone (hr.trans hi) le_rfl)
    · exact not_le_volume_of_ray hvol ⟨fun s ↦ (i, s), fun _ _ h ↦ by injection h⟩ fun s hs ↦
        lt_of_lt_of_le (Nat.pos_of_ne_zero hne) (π.antitone le_rfl (hs.trans hj))

/-- For every $n \in \mathbb{N}$, the set $\{\pi \mid |\pi| = n\}$ of plane partitions of volume
$n$ is finite. -/
theorem finite_volume_eq (n : ℕ) : {π : PlanePartition | π.volume = n}.Finite := by
  have : Finite {π : PlanePartition | π.volume = n} :=
    Finite.of_injective
      (fun (π : {π : PlanePartition | π.volume = n}) ↦
        (⟨π.val, fitsInBox_of_volume_le π.property.le⟩ : BoxPlanePartition n n n))
      fun _ _ h ↦ Subtype.ext (congrArg (fun b : BoxPlanePartition n n n ↦ b.val) h)
  exact Set.toFinite _

/-- Finite-type instance on `{π : PlanePartition // π.volume = n}`. -/
instance instFiniteVolumeSubtype (n : ℕ) : Finite {π : PlanePartition // π.volume = n} :=
  finite_volume_eq n

open PowerSeries in
/-- The **generating power series of plane partitions**
$\sum_{n \ge 0} |\mathrm{PP}_n| X^n \in R\llbracket X \rrbracket$. -/
noncomputable def generatingSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (Nat.card {π : PlanePartition // π.volume = n} : R)

open PowerSeries in
/-- Explicit power-series formula for `PlanePartition.generatingSeries`. -/
theorem generatingSeries_def (R : Type*) [CommRing R] :
    generatingSeries R =
      PowerSeries.mk fun n ↦ (Nat.card {π : PlanePartition // π.volume = n} : R) := by rfl

open PowerSeries in
/-- The $n$-th coefficient of `PlanePartition.generatingSeries R` counts plane partitions of
volume $n$. -/
@[simp, grind =] theorem coeff_generatingSeries (R : Type*) [CommRing R] (n : ℕ) :
    coeff n (generatingSeries R) = (Nat.card {π : PlanePartition // π.volume = n} : R) :=
  coeff_mk n _

open PowerSeries in
private lemma coeff_mul_prod_one_sub_X_pow {R ι : Type*} [CommRing R] (f : R⟦X⟧) (s : Finset ι)
    (e : ι → ℕ) {n : ℕ} (he : ∀ i ∈ s, n < e i) :
    coeff n (f * ∏ i ∈ s, (1 - (X : R⟦X⟧) ^ e i)) = coeff n f := by
  classical
  induction s using Finset.induction generalizing f with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← mul_assoc, ih _ fun i hi ↦ he i (Finset.mem_insert_of_mem hi)]
    exact sub_eq_zero.mp (by
      rw [← map_sub]; exact (X_pow_dvd_iff.mp ⟨-f, by ring⟩) n (he a (Finset.mem_insert_self a s)))

open PowerSeries in
/-- **Finite-cutoff coefficient theorem for MacMahon's series**: for every $n \le N$, the $n$-th
coefficient of `PlanePartition.generatingSeries R` equals the $n$-th coefficient of
$\prod_{m < N} ((1 - X^{m + 1})^{-1})^{m + 1}$. -/
theorem coeff_generatingSeries_eq_coeff_prod (R : Type*) [CommRing R] {n N : ℕ} (hnN : n ≤ N) :
    coeff n (generatingSeries R) =
      coeff n (∏ m ∈ Finset.range N,
        expand (m + 1) (Nat.succ_ne_zero m) ((invOneSubPow R (m + 1) : R⟦X⟧ˣ) : R⟦X⟧)) := by
  classical
  set M := N + 1; set P := Finset.range M ×ˢ Finset.range M
  set S_M : R⟦X⟧ := ∑ π : BoxPlanePartition M M M, (X : R⟦X⟧) ^ π.val.volume
  set U_N : R⟦X⟧ := ∏ m ∈ Finset.range N,
    expand (m + 1) (Nat.succ_ne_zero m) ((invOneSubPow R (m + 1) : R⟦X⟧ˣ) : R⟦X⟧)
  set D_N : R⟦X⟧ := ∏ m ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (m + 1)) ^ (m + 1)
  have heqv : {π : PlanePartition // π.volume = n} ≃
      {π : BoxPlanePartition M M M // π.val.volume = n} :=
    ⟨fun π ↦ ⟨⟨π.val, fitsInBox_of_volume_le
        (by omega)⟩, π.property⟩, fun π ↦ ⟨π.val.val, π.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h1 : coeff n (generatingSeries R) = coeff n S_M := by
    rw [coeff_generatingSeries, map_sum, Nat.card_congr heqv,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [coeff_X_pow, eq_comm]
  have hDU : D_N * U_N = 1 := by
    dsimp only [D_N, U_N]; rw [← Finset.prod_mul_distrib]; refine Finset.prod_eq_one fun m _ ↦ ?_
    rw [show (1 - (X : R⟦X⟧) ^ (m + 1)) ^ (m + 1) =
        expand (m + 1) (Nat.succ_ne_zero m) ((1 - X) ^ (m + 1)) by
      rw [map_pow, map_sub, map_one, expand_X],
      ← map_mul, ← invOneSubPow_inv_eq_one_sub_pow, (invOneSubPow R (m + 1)).inv_val, map_one]
  have hlow : ∏ p ∈ P.filter (fun p : ℕ × ℕ ↦ p.1 + p.2 < N), (1 - (X : R⟦X⟧) ^ (p.1 + p.2 + 1)) =
      D_N := by
    rw [← Finset.prod_fiberwise_of_maps_to fun _ hp ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2]
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hmd := Finset.mem_range.mp hm
    have hfib : ((P.filter fun p : ℕ × ℕ ↦ p.1 + p.2 < N).filter fun p ↦ p.1 + p.2 = m) =
        (Finset.range (m + 1)).image fun i ↦ (i, m - i) := by
      ext ⟨i, j⟩; simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨⟨_, _⟩, rfl⟩ ↦ ⟨i, by omega, rfl, by omega⟩,
        fun ⟨_, _, _, _⟩ ↦ ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩⟩
    have hconst : ∀ i ∈ Finset.range (m + 1),
        (1 - (X : R⟦X⟧) ^ (i + (m - i) + 1)) = 1 - (X : R⟦X⟧) ^ (m + 1) := fun i hi ↦ by
      have := Finset.mem_range.mp hi; congr 2; omega
    rw [hfib, Finset.prod_image fun _ _ _ _ h ↦ congrArg Prod.fst h,
      Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_range]
  rw [h1, show S_M = U_N * (S_M * D_N) by linear_combination -S_M * hDU,
    ← coeff_mul_prod_one_sub_X_pow (U_N * (S_M * D_N)) (P.filter fun p : ℕ × ℕ ↦ ¬ p.1 + p.2 < N)
      (fun p ↦ p.1 + p.2 + 1) fun p hp ↦ by have := not_lt.mp (Finset.mem_filter.mp hp).2; omega,
    mul_assoc, mul_assoc, ← hlow, Finset.prod_filter_mul_prod_filter_not,
    Finset.prod_product, BoxPlanePartition.sum_pow_volume_mul_prod_one_sub, ← Finset.prod_product',
    coeff_mul_prod_one_sub_X_pow U_N P _ fun p _ ↦ by omega]

open PowerSeries in
private lemma expand_invOneSubPow_eq_oneSubXPowUnit_inv_pow (R : Type*) [CommRing R] (m : ℕ) :
    expand (m + 1) (Nat.succ_ne_zero m) ((invOneSubPow R (m + 1) : R⟦X⟧ˣ) : R⟦X⟧) =
      (((oneSubXPowUnit R (m + 1) (Nat.succ_ne_zero m))⁻¹ ^ (m + 1) : R⟦X⟧ˣ) : R⟦X⟧) := by
  have hd : invOneSubPow R (m + 1) = (oneSubXPowUnit R 1 one_ne_zero)⁻¹ ^ (m + 1) := by
    rw [invOneSubPow_eq_inv_one_sub_pow]; congr 2; ext; simp
  have hexp := expand_oneSubXPowUnit_inv_zpow (R := R) (m + 1) (Nat.succ_ne_zero m)
    ((m + 1 : ℕ) : ℤ)
  rw [zpow_natCast, zpow_natCast] at hexp; rw [hd, hexp]

open PowerSeries in
/-- **MacMahon's generating series identity**: over any commutative ring $R$, the generating power
series of plane partitions equals MacMahon's formal series $M_R(X)$:
$\sum_{n = 0}^\infty |\mathrm{PP}_n| X^n = M_R(X) \in R\llbracket X \rrbracket$. -/
theorem generatingSeries_eq_macMahonSeries (R : Type*) [CommRing R] :
    generatingSeries R = macMahonSeries R := by
  ext n; rw [coeff_generatingSeries_eq_coeff_prod R le_rfl, macMahonSeries_def, coeff_mk]
  congr 1; exact Finset.prod_congr rfl fun m _ ↦ expand_invOneSubPow_eq_oneSubXPowUnit_inv_pow R m

open PowerSeries in
open scoped PowerSeries.WithPiTopology in
/-- **MacMahon's infinite-product theorem (`HasProd` form)**: in `PowerSeries.WithPiTopology` on
$R\llbracket X \rrbracket$, $\prod_{m \ge 0} ((1 - X^{m + 1})^{-1})^{m + 1}$ converges to
`PlanePartition.generatingSeries R`. -/
theorem hasProd_macMahon_generatingSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd
      (fun m : ℕ ↦ expand (m + 1) (Nat.succ_ne_zero m)
        ((invOneSubPow R (m + 1) : R⟦X⟧ˣ) : R⟦X⟧))
      (generatingSeries R) := by
  simp_rw [expand_invOneSubPow_eq_oneSubXPowUnit_inv_pow R, generatingSeries_eq_macMahonSeries R]
  exact hasProd_macMahonSeries

open PowerSeries in
open scoped PowerSeries.WithPiTopology in
/-- **MacMahon's infinite-product theorem (`tprod` form)**: over any T2 topological commutative
ring $R$ (in particular $R$ with discrete topology),
$\prod'_{m : \mathbb{N}} ((1 - X^{m + 1})^{-1})^{m + 1} = \sum_{n \ge 0} |\mathrm{PP}_n| X^n$. -/
theorem tprod_macMahon_eq_generatingSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∏' m : ℕ, expand (m + 1) (Nat.succ_ne_zero m)
      ((invOneSubPow R (m + 1) : R⟦X⟧ˣ) : R⟦X⟧)) = generatingSeries R :=
  (hasProd_macMahon_generatingSeries R).tprod_eq

/-- There is $1$ plane partition of volume $0$. -/
@[simp] theorem natCard_volume_zero : Nat.card {π : PlanePartition // π.volume = 0} = 1 :=
  Nat.cast_injective (R := ℤ) <| by
    simpa [generatingSeries_eq_macMahonSeries] using (coeff_generatingSeries ℤ 0).symm

/-- There is $1$ plane partition of volume $1$. -/
@[simp] theorem natCard_volume_one : Nat.card {π : PlanePartition // π.volume = 1} = 1 :=
  Nat.cast_injective (R := ℤ) <| by
    simpa [generatingSeries_eq_macMahonSeries] using (coeff_generatingSeries ℤ 1).symm

/-- There are $3$ plane partitions of volume $2$. -/
@[simp] theorem natCard_volume_two : Nat.card {π : PlanePartition // π.volume = 2} = 3 :=
  Nat.cast_injective (R := ℤ) <| by
    simpa [generatingSeries_eq_macMahonSeries] using (coeff_generatingSeries ℤ 2).symm

/-- There are $6$ plane partitions of volume $3$. -/
@[simp] theorem natCard_volume_three : Nat.card {π : PlanePartition // π.volume = 3} = 6 :=
  Nat.cast_injective (R := ℤ) <| by
    simpa [generatingSeries_eq_macMahonSeries] using (coeff_generatingSeries ℤ 3).symm
end PlanePartition
