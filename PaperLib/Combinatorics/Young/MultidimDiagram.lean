module

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.PlanePartition
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Combinatorics.Young.Addable

/-!
# Multidimensional Young Diagrams, Addable Cells, and Vershik–Kerov Hyperplane Geometry

Combinatorial and Euclidean-geometric foundations for $d$-dimensional Young diagrams
(`MultidimYoungDiagram d`), their addable boundary cells, canonical order isomorphisms with
$2$-dimensional (`YoungDiagram`) and $3$-dimensional (`SolidYoungDiagram`) diagrams, Euclidean
$(d-1)$-dimensional diagonal-orthogonal hyperplane profiles (`hyperplaneProfile`), the $45^\circ$
Vershik–Kerov isometric rotation (`vershikKerovIso2D`), and discrete row-shape and diagonal-ray
length functions (`YoungDiagram.rowShapeFun`, `MultidimYoungDiagram.diagRayLength`).

## Main declarations

- `MultidimYoungDiagram`, `MultidimYoungDiagram.volume`, `MultidimYoungDiagram.unitBox`,
  `MultidimYoungDiagram.lt_volume_of_mem`, `MultidimYoungDiagram.instFintypeVolumeEq`,
  `MultidimYoungDiagram.nonempty_volume_eq`, `MultidimYoungDiagram.orderIsoYoungDiagram`,
  `MultidimYoungDiagram.orderIsoSolidYoungDiagram`, `MultidimYoungDiagram.ydTwoOne`.
- `MultidimYoungDiagram.IsAddable`, `MultidimYoungDiagram.addables`,
  `MultidimYoungDiagram.addables_nonempty`, `MultidimYoungDiagram.addables_unitBox_zero`,
  `MultidimYoungDiagram.addCell`, `MultidimYoungDiagram.IsAddable.mem_addCell_iff`,
  `MultidimYoungDiagram.IsAddable.volume_addCell`, `MultidimYoungDiagram.IsAddable.addCell_mem_iff`,
  `MultidimYoungDiagram.le_iff_existsUnique_addable_addCell`,
  `MultidimYoungDiagram.sum_volume_succ_ite_le_eq_sum_addables`,
  `MultidimYoungDiagram.orderIsoYoungDiagram_addCell`,
  `MultidimYoungDiagram.addables_orderIsoYoungDiagram`.
- `MultidimYoungDiagram.cubeBody`, `MultidimYoungDiagram.diagVec`,
  `MultidimYoungDiagram.unitDiagVec`, `MultidimYoungDiagram.norm_diagVec`,
  `MultidimYoungDiagram.norm_unitDiagVec`, `MultidimYoungDiagram.diagOrthHyperplane`,
  `MultidimYoungDiagram.finrank_diagOrthHyperplane`, `MultidimYoungDiagram.hyperplaneProfile`,
  `MultidimYoungDiagram.hyperplaneProfile_nonneg`, `MultidimYoungDiagram.hyperplaneProfile_bot`,
  `MultidimYoungDiagram.hyperplaneProfile_mono`,
  `MultidimYoungDiagram.hyperplaneProfile_unitBox_zero`,
  `MultidimYoungDiagram.vershikKerovIso2D`.
- `YoungDiagram.rowShapeFun`, `YoungDiagram.scaledRowShapeFun`,
  `YoungDiagram.averageRowShapeFun`, `YoungDiagram.sum_range_rowShapeFun_eq_card`,
  `MultidimYoungDiagram.diagRaySlice`, `MultidimYoungDiagram.diagRayLength`,
  `MultidimYoungDiagram.averageDiagRayLength`.
-/

public section

/-! ### Generic $d$-dimensional Young diagrams -/

/-- A **$d$-dimensional Young diagram** is a finite lower set of lattice cells in $\mathbb{N}^d$
under the coordinatewise partial order. -/
@[ext]
structure MultidimYoungDiagram (d : ℕ) where
  /-- The finite set of lattice cells in $\mathbb{N}^d$ belonging to the diagram. -/
  cells : Finset (Fin d → ℕ)
  /-- Downward closure of `cells` in the coordinatewise partial order on $\mathbb{N}^d$. -/
  isLowerSet : IsLowerSet (cells : Set (Fin d → ℕ))

namespace MultidimYoungDiagram

section Basic

variable {d : ℕ}

/-- `SetLike` membership of lattice cells in $\mathbb{N}^d$ for a `MultidimYoungDiagram d`. -/
instance instSetLike : SetLike (MultidimYoungDiagram d) (Fin d → ℕ) where
  coe D := D.cells
  coe_injective _ _ h := by rwa [MultidimYoungDiagram.ext_iff, ← Finset.coe_inj]

/-- Inclusion partial order on $d$-dimensional Young diagrams. -/
instance instPartialOrder : PartialOrder (MultidimYoungDiagram d) :=
  .ofSetLike (MultidimYoungDiagram d)

/-- The empty $d$-dimensional Young diagram as bottom element. -/
instance instOrderBot : OrderBot (MultidimYoungDiagram d) where
  bot := ⟨∅, by rw [Finset.coe_empty]; exact isLowerSet_empty⟩
  bot_le _ _ hx := absurd hx (Finset.notMem_empty _)

@[simp, grind =] theorem mem_cells {D : MultidimYoungDiagram d} {x : Fin d → ℕ} :
    x ∈ D.cells ↔ x ∈ D := Iff.rfl

@[simp] theorem mem_mk {cells : Finset (Fin d → ℕ)}
    {h : IsLowerSet (cells : Set (Fin d → ℕ))} {x : Fin d → ℕ} :
    x ∈ mk cells h ↔ x ∈ cells := Iff.rfl

@[simp] theorem cells_bot : (⊥ : MultidimYoungDiagram d).cells = ∅ := by rfl

@[simp] theorem notMem_bot (x : Fin d → ℕ) : x ∉ (⊥ : MultidimYoungDiagram d) :=
  Finset.notMem_empty x

/-- Decidable cell membership in a $d$-dimensional Young diagram. -/
instance decidableMem (D : MultidimYoungDiagram d) : DecidablePred (· ∈ D) :=
  inferInstanceAs (DecidablePred (· ∈ D.cells))

/-- Decidable equality on $d$-dimensional Young diagrams via their finite cell sets. -/
instance instDecidableEq : DecidableEq (MultidimYoungDiagram d) := fun D₁ D₂ ↦
  decidable_of_iff (D₁.cells = D₂.cells) MultidimYoungDiagram.ext_iff.symm

/-- Decidable inclusion order on $d$-dimensional Young diagrams. -/
instance instDecidableLE : DecidableLE (MultidimYoungDiagram d) := fun D₁ D₂ ↦
  decidable_of_iff (D₁.cells ⊆ D₂.cells) Iff.rfl

/-- Downward closure of membership in a `MultidimYoungDiagram d`. -/
theorem mem_of_le (D : MultidimYoungDiagram d) {x y : Fin d → ℕ}
    (hxy : x ≤ y) (hy : y ∈ D) : x ∈ D := D.isLowerSet hxy hy

/-- The **volume** (number of cells) $|D|$ of a $d$-dimensional Young diagram. -/
def volume (D : MultidimYoungDiagram d) : ℕ := D.cells.card

/-- Explicit cardinality formula for `MultidimYoungDiagram.volume`. -/
theorem volume_def (D : MultidimYoungDiagram d) : D.volume = D.cells.card := by rfl

@[simp] theorem volume_bot : (⊥ : MultidimYoungDiagram d).volume = 0 := by rfl

@[simp] theorem volume_mk (cells : Finset (Fin d → ℕ))
    (h : IsLowerSet (cells : Set (Fin d → ℕ))) : (mk cells h).volume = cells.card := by rfl

theorem volume_mono {D₁ D₂ : MultidimYoungDiagram d} (h : D₁ ≤ D₂) :
    D₁.volume ≤ D₂.volume := Finset.card_le_card h

/-- The single-box $d$-dimensional Young diagram $\{0\} \subseteq \mathbb{N}^d$. -/
def unitBox (d : ℕ) : MultidimYoungDiagram d :=
  ⟨{0}, fun _ _ hxy hy ↦ by
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hy ⊢; subst hy
    exact nonpos_iff_eq_zero.mp hxy⟩

@[simp] theorem cells_unitBox (d : ℕ) : (unitBox d).cells = {0} := by rfl

@[simp] theorem mem_unitBox {x : Fin d → ℕ} : x ∈ unitBox d ↔ x = 0 := Finset.mem_singleton

@[simp] theorem volume_unitBox (d : ℕ) : (unitBox d).volume = 1 := by rfl

/-- Distinct $d$-dimensional Young diagrams (`⊥` vs `unitBox d`). -/
instance instNontrivial : Nontrivial (MultidimYoungDiagram d) :=
  ⟨⟨⊥, unitBox d, fun h ↦ by have := congrArg volume h; simp at this⟩⟩

/-- Every coordinate of a cell in a $d$-dimensional Young diagram is strictly smaller than its
volume. -/
theorem lt_volume_of_mem (D : MultidimYoungDiagram d) {x : Fin d → ℕ}
    (hx : x ∈ D) (i : Fin d) : x i < D.volume := by
  let emb : ℕ ↪ (Fin d → ℕ) :=
    ⟨fun m ↦ Function.update x i m, fun _ _ h ↦ by simpa using congrFun h i⟩
  have hsub : (Finset.range (x i + 1)).map emb ⊆ D.cells := fun _ hy ↦ by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hy
    refine D.mem_of_le (y := x) (fun j ↦ ?_) hx
    change Function.update x i m j ≤ x j
    by_cases hij : j = i
    · subst hij; simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    · simp [hij]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_range] at hcard
  exact Nat.lt_of_succ_le hcard

/-- The bounding box $\{0, \dots, n - 1\}^d \subseteq \mathbb{N}^d$ containing every diagram of
volume $n$. -/
def volumeBoundBox (d n : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.range n

@[simp] theorem mem_volumeBoundBox {n : ℕ} {x : Fin d → ℕ} :
    x ∈ volumeBoundBox d n ↔ ∀ i : Fin d, x i < n := by simp [volumeBoundBox]

/-- Every cell of a diagram of volume $n$ lies inside `volumeBoundBox d n`. -/
theorem cells_subset_volumeBoundBox {D : MultidimYoungDiagram d} {n : ℕ} (hD : D.volume = n) :
    D.cells ⊆ volumeBoundBox d n := fun _ hx ↦
  mem_volumeBoundBox.mpr fun i ↦ hD ▸ D.lt_volume_of_mem hx i

/-- Constructive `Fintype` instance on $d$-dimensional Young diagrams of fixed volume $n$, built
by filtering the powerset of the bounding box $\{0, \dots, n - 1\}^d$. -/
instance instFintypeVolumeEq (d n : ℕ) : Fintype {D : MultidimYoungDiagram d // D.volume = n} :=
  let valid : Finset (Finset (Fin d → ℕ)) :=
    (volumeBoundBox d n).powerset.filter fun S ↦
      S.card = n ∧ ∀ x ∈ S, ∀ y ∈ volumeBoundBox d n, y ≤ x → y ∈ S
  have hLower {S : Finset (Fin d → ℕ)} (hS : S ∈ valid) :
      IsLowerSet (S : Set (Fin d → ℕ)) := fun a b hba ha ↦ by
    have hmem := Finset.mem_filter.mp hS
    have hbBox : b ∈ volumeBoundBox d n := mem_volumeBoundBox.mpr fun i ↦
      lt_of_le_of_lt (hba i) (mem_volumeBoundBox.mp (Finset.mem_powerset.mp hmem.1 ha) i)
    exact hmem.2.2 a ha b hbBox hba
  let toDiag (s : {S // S ∈ valid}) : {D : MultidimYoungDiagram d // D.volume = n} :=
    ⟨⟨s.val, hLower s.property⟩, (volume_mk s.val (hLower s.property)).trans
        (Finset.mem_filter.mp s.property).2.1⟩
  Fintype.ofSurjective toDiag fun ⟨D, hD⟩ ↦
    ⟨⟨D.cells, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (cells_subset_volumeBoundBox hD),
          (volume_def D).symm.trans hD, fun x hx y _ hyx ↦ D.mem_of_le hyx hx⟩⟩,
      Subtype.ext (MultidimYoungDiagram.ext rfl)⟩

/-- For every $d \ge 1$ and $n \in \mathbb{N}$, there exists a $d$-dimensional Young diagram of
volume $n$ (for example, the line diagram along axis $0$). -/
theorem nonempty_volume_eq {d : ℕ} [NeZero d] (n : ℕ) :
    Nonempty {D : MultidimYoungDiagram d // D.volume = n} := by
  let i0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let f : ℕ ↪ (Fin d → ℕ) :=
    ⟨fun k ↦ Function.update (0 : Fin d → ℕ) i0 k,
      fun _ _ h ↦ by simpa using congrFun h i0⟩
  refine ⟨⟨⟨(Finset.range n).map f, ?_⟩, by simp [volume]⟩⟩
  intro a b hba ha
  simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_range] at ha ⊢
  obtain ⟨k, hk, rfl⟩ := ha
  have hbi0 : b i0 ≤ k := by
    have h0 := hba i0
    change b i0 ≤ Function.update (0 : Fin d → ℕ) i0 k i0 at h0
    simpa using h0
  refine ⟨b i0, lt_of_le_of_lt hbi0 hk, funext fun j ↦ ?_⟩
  change Function.update (0 : Fin d → ℕ) i0 (b i0) j = b j
  by_cases hj : j = i0
  · subst hj; simp
  · have hle := hba j
    change b j ≤ Function.update (0 : Fin d → ℕ) i0 k j at hle
    simp only [Function.update_of_ne hj, Pi.zero_apply] at hle ⊢
    exact (Nat.eq_zero_of_le_zero hle).symm

end Basic

/-! ### Canonical order isomorphisms in dimensions $2$ and $3$ -/

section LowDimIsos

/-- Coordinate order isomorphism between $\mathbb{N}^{\mathrm{Fin}\;2}$ and $\mathbb{N} \times
\mathbb{N}$. -/
def fin2EquivProd : (Fin 2 → ℕ) ≃o (ℕ × ℕ) where
  toFun x := (x 0, x 1)
  invFun p := ![p.1, p.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_rel_iff' :=
    ⟨fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1⟩⟩

/-- **Canonical order isomorphism** `MultidimYoungDiagram 2 ≃o YoungDiagram` identifying
$2$-dimensional diagrams in $\mathbb{N}^{\mathrm{Fin}\;2}$ with Mathlib `YoungDiagram`s. -/
def orderIsoYoungDiagram : MultidimYoungDiagram 2 ≃o YoungDiagram where
  toFun D :=
    { cells := D.cells.map fin2EquivProd.toEquiv.toEmbedding
      isLowerSet := fun _ _ hba ha ↦ by
        rw [Finset.mem_coe, Finset.mem_map_equiv] at ha ⊢
        exact D.isLowerSet (fin2EquivProd.symm.monotone hba) ha }
  invFun μ :=
    { cells := μ.cells.map fin2EquivProd.symm.toEquiv.toEmbedding
      isLowerSet := fun _ _ hba ha ↦ by
        rw [Finset.mem_coe, Finset.mem_map_equiv] at ha ⊢
        exact μ.isLowerSet (fin2EquivProd.monotone hba) ha }
  left_inv D := by ext x; simp [Finset.mem_map_equiv]
  right_inv μ := by ext p; simp [Finset.mem_map_equiv]
  map_rel_iff' {D₁ D₂} := by
    refine ⟨fun h x hx ↦ ?_, fun h p hp ↦ ?_⟩
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp (h (Finset.mem_map.mpr ⟨x, hx, rfl⟩))
      exact fin2EquivProd.injective hyx ▸ hy
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
      exact Finset.mem_map.mpr ⟨x, h hx, rfl⟩

@[simp] theorem mem_orderIsoYoungDiagram {D : MultidimYoungDiagram 2} {p : ℕ × ℕ} :
    p ∈ orderIsoYoungDiagram D ↔ ![p.1, p.2] ∈ D := by
  change p ∈ D.cells.map fin2EquivProd.toEquiv.toEmbedding ↔ _
  rw [Finset.mem_map_equiv]; rfl

@[simp] theorem mem_orderIsoYoungDiagram_symm {μ : YoungDiagram} {x : Fin 2 → ℕ} :
    x ∈ orderIsoYoungDiagram.symm μ ↔ (x 0, x 1) ∈ μ := by
  change x ∈ μ.cells.map fin2EquivProd.symm.toEquiv.toEmbedding ↔ _
  rw [Finset.mem_map_equiv]; rfl

@[simp] theorem orderIsoYoungDiagram_apply_cells (D : MultidimYoungDiagram 2) :
    (orderIsoYoungDiagram D).cells = D.cells.map fin2EquivProd.toEquiv.toEmbedding := by rfl

@[simp] theorem orderIsoYoungDiagram_symm_apply_cells (μ : YoungDiagram) :
    (orderIsoYoungDiagram.symm μ).cells =
      μ.cells.map fin2EquivProd.symm.toEquiv.toEmbedding := by rfl

/-- `orderIsoYoungDiagram` preserves cell cardinality / volume. -/
@[simp] theorem card_orderIsoYoungDiagram (D : MultidimYoungDiagram 2) :
    (orderIsoYoungDiagram D).card = D.volume := Finset.card_map _

@[simp] theorem volume_orderIsoYoungDiagram_symm (μ : YoungDiagram) :
    (orderIsoYoungDiagram.symm μ).volume = μ.card := Finset.card_map _

/-- Coordinate order isomorphism between $\mathbb{N}^{\mathrm{Fin}\;3}$ and
$\mathbb{N} \times \mathbb{N} \times \mathbb{N}$. -/
def fin3EquivProd : (Fin 3 → ℕ) ≃o (ℕ × ℕ × ℕ) where
  toFun x := (x 0, x 1, x 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_rel_iff' :=
    ⟨fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1, h 2⟩⟩

/-- **Canonical order isomorphism** `MultidimYoungDiagram 3 ≃o SolidYoungDiagram` identifying
$3$-dimensional diagrams in $\mathbb{N}^{\mathrm{Fin}\;3}$ with `SolidYoungDiagram`. -/
def orderIsoSolidYoungDiagram : MultidimYoungDiagram 3 ≃o SolidYoungDiagram where
  toFun D :=
    { cells := D.cells.map fin3EquivProd.toEquiv.toEmbedding
      isLowerSet := fun _ _ hba ha ↦ by
        rw [Finset.mem_coe, Finset.mem_map_equiv] at ha ⊢
        exact D.isLowerSet (fin3EquivProd.symm.monotone hba) ha }
  invFun S :=
    { cells := S.cells.map fin3EquivProd.symm.toEquiv.toEmbedding
      isLowerSet := fun _ _ hba ha ↦ by
        rw [Finset.mem_coe, Finset.mem_map_equiv] at ha ⊢
        exact S.isLowerSet (fin3EquivProd.monotone hba) ha }
  left_inv D := by ext x; simp [Finset.mem_map_equiv]
  right_inv S := by ext p; simp [Finset.mem_map_equiv]
  map_rel_iff' {D₁ D₂} := by
    refine ⟨fun h x hx ↦ ?_, fun h p hp ↦ ?_⟩
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp (h (Finset.mem_map.mpr ⟨x, hx, rfl⟩))
      exact fin3EquivProd.injective hyx ▸ hy
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
      exact Finset.mem_map.mpr ⟨x, h hx, rfl⟩

@[simp] theorem mem_orderIsoSolidYoungDiagram {D : MultidimYoungDiagram 3} {p : ℕ × ℕ × ℕ} :
    p ∈ orderIsoSolidYoungDiagram D ↔ ![p.1, p.2.1, p.2.2] ∈ D := by
  change p ∈ D.cells.map fin3EquivProd.toEquiv.toEmbedding ↔ _
  rw [Finset.mem_map_equiv]; rfl

@[simp] theorem mem_orderIsoSolidYoungDiagram_symm {S : SolidYoungDiagram} {x : Fin 3 → ℕ} :
    x ∈ orderIsoSolidYoungDiagram.symm S ↔ (x 0, x 1, x 2) ∈ S := by
  change x ∈ S.cells.map fin3EquivProd.symm.toEquiv.toEmbedding ↔ _
  rw [Finset.mem_map_equiv]; rfl

@[simp] theorem orderIsoSolidYoungDiagram_apply_cells (D : MultidimYoungDiagram 3) :
    (orderIsoSolidYoungDiagram D).cells =
      D.cells.map fin3EquivProd.toEquiv.toEmbedding := by rfl

@[simp] theorem orderIsoSolidYoungDiagram_symm_apply_cells (S : SolidYoungDiagram) :
    (orderIsoSolidYoungDiagram.symm S).cells =
      S.cells.map fin3EquivProd.symm.toEquiv.toEmbedding := by rfl

/-- `orderIsoSolidYoungDiagram` preserves volume. -/
@[simp] theorem volume_orderIsoSolidYoungDiagram (D : MultidimYoungDiagram 3) :
    (orderIsoSolidYoungDiagram D).volume = D.volume := by
  rw [SolidYoungDiagram.volume_def, orderIsoSolidYoungDiagram_apply_cells, Finset.card_map,
    volume_def]

@[simp] theorem volume_orderIsoSolidYoungDiagram_symm (S : SolidYoungDiagram) :
    (orderIsoSolidYoungDiagram.symm S).volume = S.volume := by
  rw [volume_def, orderIsoSolidYoungDiagram_symm_apply_cells, Finset.card_map,
    SolidYoungDiagram.volume_def]

/-- Concrete witness $2$-dimensional Young diagram corresponding to the staircase partition
$(2, 1)$ of volume $3$. -/
def ydTwoOne : MultidimYoungDiagram 2 :=
  orderIsoYoungDiagram.symm (YoungDiagram.ofRowLens [2, 1] (by decide))

theorem orderIsoYoungDiagram_ydTwoOne :
    orderIsoYoungDiagram ydTwoOne = YoungDiagram.ofRowLens [2, 1] (by decide) :=
  orderIsoYoungDiagram.apply_symm_apply _

@[simp]
theorem volume_ydTwoOne : ydTwoOne.volume = 3 := by
  rw [ydTwoOne, volume_orderIsoYoungDiagram_symm]
  have hanti : Antitone (![2, 1] : Fin 2 → ℕ) := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  have heq : YoungDiagram.ofRowLens [2, 1] (by decide) =
      YoungDiagram.ofRowLensFin ![2, 1] hanti := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    match i with
    | 0 =>
      exact (YoungDiagram.rowLen_ofRowLens (w := [2, 1]) (hw := by decide) ⟨0, by decide⟩).trans
        (YoungDiagram.rowLen_ofRowLensFin ![2, 1] hanti 0).symm
    | 1 =>
      exact (YoungDiagram.rowLen_ofRowLens (w := [2, 1]) (hw := by decide) ⟨1, by decide⟩).trans
        (YoungDiagram.rowLen_ofRowLensFin ![2, 1] hanti 1).symm
    | i + 2 =>
      rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le ![2, 1] hanti (by omega)]
      by_contra hne
      have hmem := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
      rw [YoungDiagram.mem_ofRowLens] at hmem; simp at hmem
  rw [heq, YoungDiagram.card_ofRowLensFin]; decide

end LowDimIsos

/-! ### Addable cells and one-box extensions -/

section Addable

variable {d : ℕ}

/-- A lattice cell $c \in \mathbb{N}^d$ is **addable** to $D$ if $c \notin D$ and every cell
strictly below $c$ in the coordinatewise partial order belongs to $D$. -/
def IsAddable (D : MultidimYoungDiagram d) (c : Fin d → ℕ) : Prop :=
  c ∉ D ∧ ∀ x < c, x ∈ D

/-- Defining equivalence of `MultidimYoungDiagram.IsAddable`. -/
theorem isAddable_def (D : MultidimYoungDiagram d) (c : Fin d → ℕ) :
    D.IsAddable c ↔ c ∉ D ∧ ∀ x < c, x ∈ D := Iff.rfl

/-- Decidability of `MultidimYoungDiagram.IsAddable` via the finite lower box below $c$. -/
instance instDecidableIsAddable (D : MultidimYoungDiagram d) (c : Fin d → ℕ) :
    Decidable (D.IsAddable c) :=
  decidable_of_iff
    (c ∉ D.cells ∧
      ((Fintype.piFinset fun i : Fin d ↦ Finset.range (c i + 1)).erase c) ⊆ D.cells)
    (by
      rw [isAddable_def, Finset.subset_iff]
      refine and_congr Iff.rfl ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
      · exact h (Finset.mem_erase.mpr ⟨hx.ne, Fintype.mem_piFinset.mpr fun i ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hx.le i))⟩)
      · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
        refine h x (lt_of_le_of_ne (fun i ↦ ?_) hne)
        exact Nat.le_of_lt_succ (Finset.mem_range.mp (Fintype.mem_piFinset.mp hmem i)))

/-- Every coordinate of an addable cell of $D$ is bounded above by `D.volume`. -/
theorem IsAddable.le_volume {D : MultidimYoungDiagram d} {c : Fin d → ℕ}
    (hc : D.IsAddable c) (i : Fin d) : c i ≤ D.volume := by
  rcases Nat.eq_zero_or_pos (c i) with h0 | hpos
  · omega
  · let y : Fin d → ℕ := Function.update c i (c i - 1)
    have hy : y < c := lt_of_le_of_ne
      (fun j ↦ by
        by_cases h : j = i
        · subst h; simp only [y, Function.update_self]; omega
        · simp [y, h])
      (fun h ↦ by have := congrFun h i; simp [y] at this; omega)
    have hlt := D.lt_volume_of_mem (hc.2 y hy) i
    simp only [y, Function.update_self] at hlt; omega

/-- The finite set of addable cells of a $d$-dimensional Young diagram $D$. -/
def addables (D : MultidimYoungDiagram d) : Finset (Fin d → ℕ) :=
  (volumeBoundBox d (D.volume + 1)).filter (D.IsAddable)

@[simp] theorem mem_addables {D : MultidimYoungDiagram d} {c : Fin d → ℕ} :
    c ∈ D.addables ↔ D.IsAddable c := by
  simp only [addables, Finset.mem_filter, mem_volumeBoundBox, and_iff_right_iff_imp]
  exact fun hc i ↦ Nat.lt_succ_of_le (hc.le_volume i)

/-- Every diagram in dimension $d > 0$ has at least one addable cell. -/
theorem addables_nonempty (hd : 0 < d) (D : MultidimYoungDiagram d) :
    D.addables.Nonempty := by
  let i0 : Fin d := ⟨0, hd⟩
  let P : ℕ → Prop := fun m ↦ Function.update (0 : Fin d → ℕ) i0 m ∉ D
  have hEx : ∃ m : ℕ, P m := ⟨D.volume, fun hmem ↦ by
    have hlt := D.lt_volume_of_mem hmem i0; simp at hlt⟩
  classical
  let m0 := Nat.find hEx
  have hm0 : Function.update (0 : Fin d → ℕ) i0 m0 ∉ D := Nat.find_spec hEx
  refine ⟨Function.update (0 : Fin d → ℕ) i0 m0,
    mem_addables.mpr ⟨hm0, fun x hx ↦ ?_⟩⟩
  have hx0 : ∀ j : Fin d, j ≠ i0 → x j = 0 := fun j hj ↦ by
    simpa [Function.update_of_ne hj] using hx.le j
  have hlt : x i0 < m0 := by
    have hle : x i0 ≤ m0 := by simpa using hx.le i0
    refine lt_of_le_of_ne hle fun heq ↦ hx.ne (funext fun j ↦ ?_)
    by_cases hj : j = i0
    · subst hj; simpa using heq
    · simp [hj, hx0 j hj]
  have hxeq : x = Function.update (0 : Fin d → ℕ) i0 (x i0) := funext fun j ↦ by
    by_cases hj : j = i0
    · subst hj; simp
    · simp [hj, hx0 j hj]
  rw [hxeq]
  exact Classical.not_not.mp (Nat.find_min hEx hlt)

/-- Sharpness witness at $d = 0$: the unique $1$-cell diagram `unitBox 0` exhausts $\mathbb{N}^0$
and therefore has no addable cells. -/
theorem addables_unitBox_zero : (unitBox 0).addables = ∅ := by
  ext c
  simp only [mem_addables, isAddable_def, mem_unitBox, Finset.notMem_empty, iff_false, not_and]
  exact fun hnot ↦ absurd (Subsingleton.elim c 0) hnot

/-- The $d$-dimensional Young diagram obtained by adjoining the principal lower set of $c$ to $D$.
When `D.IsAddable c`, this adds precisely the single cell $c$. -/
def addCell (D : MultidimYoungDiagram d) (c : Fin d → ℕ) : MultidimYoungDiagram d where
  cells := D.cells ∪ Fintype.piFinset fun i : Fin d ↦ Finset.range (c i + 1)
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, mem_cells,
      Fintype.mem_piFinset, Finset.mem_range] at ha ⊢
    rcases ha with ha | ha
    · exact .inl (D.mem_of_le hba ha)
    · exact .inr fun i ↦ lt_of_le_of_lt (hba i) (ha i)

@[simp] theorem mem_addCell {D : MultidimYoungDiagram d} {c x : Fin d → ℕ} :
    x ∈ D.addCell c ↔ x ∈ D ∨ x ≤ c := by
  change x ∈ D.cells ∪ Fintype.piFinset (fun i : Fin d ↦ Finset.range (c i + 1)) ↔ _
  simp only [Finset.mem_union, mem_cells, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
  rfl

theorem le_addCell (D : MultidimYoungDiagram d) (c : Fin d → ℕ) : D ≤ D.addCell c :=
  fun _ hx ↦ mem_addCell.mpr (.inl hx)

theorem mem_addCell_self (D : MultidimYoungDiagram d) (c : Fin d → ℕ) : c ∈ D.addCell c :=
  mem_addCell.mpr (.inr le_rfl)

namespace IsAddable

/-- Adding an addable cell adds precisely that single cell. -/
theorem mem_addCell_iff {D : MultidimYoungDiagram d} {c x : Fin d → ℕ}
    (hc : D.IsAddable c) : x ∈ D.addCell c ↔ x ∈ D ∨ x = c := by
  rw [mem_addCell]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx.imp_right le_of_eq⟩
  rcases hx with hx | hle
  · exact .inl hx
  · by_cases heq : x = c
    · exact .inr heq
    · exact .inl (hc.2 x (lt_of_le_of_ne hle heq))

@[simp] theorem cells_addCell_eq_insert {D : MultidimYoungDiagram d} {c : Fin d → ℕ}
    (hc : D.IsAddable c) : (D.addCell c).cells = insert c D.cells := by
  ext x; simp [hc.mem_addCell_iff, or_comm]

/-- Adding an addable cell increases the volume by $1$. -/
@[simp] theorem volume_addCell {D : MultidimYoungDiagram d} {c : Fin d → ℕ}
    (hc : D.IsAddable c) : (D.addCell c).volume = D.volume + 1 := by
  rw [volume, hc.cells_addCell_eq_insert]
  exact Finset.card_insert_of_notMem hc.1

/-- Equivalence form of `IsAddable.mem_addCell_iff` for membership in `D.addCell c`. -/
theorem addCell_mem_iff {D : MultidimYoungDiagram d} {c x : Fin d → ℕ}
    (hc : D.IsAddable c) : x ∈ D.addCell c ↔ x = c ∨ x ∈ D := by
  rw [hc.mem_addCell_iff, or_comm]

end IsAddable

/-- **Covering relation characterization**: when $|E| = |D| + 1$, inclusion $D \le E$ holds if and
only if there is a unique addable cell $c$ of $D$ such that $E = D \cup \{c\}$. -/
theorem le_iff_existsUnique_addable_addCell {D E : MultidimYoungDiagram d}
    (hvol : E.volume = D.volume + 1) :
    D ≤ E ↔ ∃! c : Fin d → ℕ, D.IsAddable c ∧ E = D.addCell c := by
  refine ⟨fun hle ↦ ?_, fun ⟨c, ⟨_, hEq⟩, _⟩ ↦ hEq ▸ D.le_addCell c⟩
  have hsdiff : (E.cells \ D.cells).card = 1 := by
    rw [Finset.card_sdiff_of_subset hle]
    change E.volume - D.volume = 1; omega
  obtain ⟨c, hcEq⟩ := Finset.card_eq_one.mp hsdiff
  have hcMem : c ∈ E.cells \ D.cells := hcEq ▸ Finset.mem_singleton_self c
  have hcE : c ∈ E := (Finset.mem_sdiff.mp hcMem).1
  have hcNotD : c ∉ D := (Finset.mem_sdiff.mp hcMem).2
  have hAdd : D.IsAddable c := ⟨hcNotD, fun x hx ↦ by
    have hxE : x ∈ E := E.mem_of_le hx.le hcE
    by_contra hxNotD
    have hxSdiff : x ∈ E.cells \ D.cells := Finset.mem_sdiff.mpr ⟨hxE, hxNotD⟩
    rw [hcEq, Finset.mem_singleton] at hxSdiff
    exact hx.ne hxSdiff⟩
  have hEq : E = D.addCell c := by
    ext x
    rw [mem_cells, mem_cells, hAdd.mem_addCell_iff]
    refine ⟨fun hxE ↦ ?_, fun hx ↦ hx.elim (fun h ↦ hle h) (fun h ↦ h ▸ hcE)⟩
    by_cases hxD : x ∈ D
    · exact .inl hxD
    · right
      have hxSdiff : x ∈ E.cells \ D.cells := Finset.mem_sdiff.mpr ⟨hxE, hxD⟩
      rwa [hcEq, Finset.mem_singleton] at hxSdiff
  refine ⟨c, ⟨hAdd, hEq⟩, fun c' ⟨hc'Add, hc'Eq⟩ ↦ ?_⟩
  have hc'Mem : c' ∈ E.cells \ D.cells :=
    Finset.mem_sdiff.mpr ⟨hc'Eq ▸ D.mem_addCell_self c', hc'Add.1⟩
  rwa [hcEq, Finset.mem_singleton] at hc'Mem

/-- Summing a function over all volume-$(n + 1)$ diagrams $E \ge D$ equals summing over the
addable cells of $D$. -/
theorem sum_volume_succ_ite_le_eq_sum_addables {M : Type*} [AddCommMonoid M]
    {D : MultidimYoungDiagram d} {n : ℕ} (hD : D.volume = n)
    (f : MultidimYoungDiagram d → M) :
    (∑ E : {E : MultidimYoungDiagram d // E.volume = n + 1},
      if D ≤ E.val then f E.val else 0) =
      ∑ c ∈ D.addables, f (D.addCell c) := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun c hc ↦ ⟨D.addCell c, by
      rw [(mem_addables.mp hc).volume_addCell, hD]⟩) ?_ ?_ ?_ ?_).symm
  · intro c _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.le_addCell c⟩
  · intro c₁ hc₁ c₂ hc₂ heq
    have hcell : D.addCell c₁ = D.addCell c₂ := congrArg Subtype.val heq
    have hm : c₁ ∈ D.addCell c₂ := hcell ▸ D.mem_addCell_self c₁
    exact ((mem_addables.mp hc₂).mem_addCell_iff.mp hm).resolve_left (mem_addables.mp hc₁).1
  · intro E hE
    have hvol : E.val.volume = D.volume + 1 := E.property.trans (congrArg (· + 1) hD.symm)
    obtain ⟨c, ⟨hcAdd, hcEq⟩, _⟩ :=
      (le_iff_existsUnique_addable_addCell hvol).mp (Finset.mem_filter.mp hE).2
    exact ⟨c, mem_addables.mpr hcAdd, Subtype.ext hcEq.symm⟩
  · intro _ _; rfl

/-- Compatibility of `orderIsoYoungDiagram` with `addCell`. -/
@[simp] theorem orderIsoYoungDiagram_addCell (D : MultidimYoungDiagram 2) (c : Fin 2 → ℕ) :
    orderIsoYoungDiagram (D.addCell c) = (orderIsoYoungDiagram D).addCell (c 0, c 1) := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, mem_orderIsoYoungDiagram, mem_addCell,
    YoungDiagram.mem_addCell]
  refine or_congr_right ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ k ↦ ?_⟩
  fin_cases k <;> assumption

/-- Compatibility of `orderIsoYoungDiagram` with `IsAddable`. -/
theorem isAddable_orderIsoYoungDiagram_iff {D : MultidimYoungDiagram 2} {p : ℕ × ℕ} :
    (orderIsoYoungDiagram D).IsAddable p ↔ D.IsAddable ![p.1, p.2] := by
  simp only [YoungDiagram.isAddable_def, isAddable_def, mem_orderIsoYoungDiagram]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h q hq ↦ ?_⟩
  · have hlt : (x 0, x 1) < p := by
      rw [Prod.lt_iff]
      by_cases h0 : x 0 = p.1
      · right; refine ⟨hx.le 0, lt_of_le_of_ne (hx.le 1) fun h1 ↦ hx.ne ?_⟩
        funext i; fin_cases i <;> assumption
      · left; exact ⟨lt_of_le_of_ne (hx.le 0) h0, hx.le 1⟩
    simpa [show ![x 0, x 1] = x by funext i; fin_cases i <;> rfl] using h (x 0, x 1) hlt
  · refine h ![q.1, q.2] (lt_of_le_of_ne ?_ fun heq ↦
      hq.ne (Prod.ext (congrFun heq 0) (congrFun heq 1)))
    intro i; fin_cases i <;> [exact hq.le.1; exact hq.le.2]

/-- `orderIsoYoungDiagram` maps `D.addables` bijectively onto
`(orderIsoYoungDiagram D).addables`. -/
theorem addables_orderIsoYoungDiagram (D : MultidimYoungDiagram 2) :
    (orderIsoYoungDiagram D).addables =
      D.addables.map fin2EquivProd.toEquiv.toEmbedding := by
  ext p
  rw [YoungDiagram.mem_addables, Finset.mem_map_equiv, mem_addables]
  exact isAddable_orderIsoYoungDiagram_iff

end Addable

/-! ### Euclidean $(d-1)$-hyperplane geometry and Vershik–Kerov rotation -/

section EuclideanGeometry

/-- The **unit hypercube body** of a $d$-dimensional Young diagram $D$ in $\mathbb{R}^d$,
$\bigcup_{c \in D} \prod_{i=0}^{d-1} [c_i, c_i + 1]$. -/
def cubeBody {d : ℕ} (D : MultidimYoungDiagram d) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ c ∈ D.cells, {x : EuclideanSpace ℝ (Fin d) |
    ∀ i : Fin d, (c i : ℝ) ≤ x i ∧ x i ≤ (c i : ℝ) + 1}

/-- Membership characterization for `MultidimYoungDiagram.cubeBody`. -/
theorem mem_cubeBody_iff {d : ℕ} {D : MultidimYoungDiagram d}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ D.cubeBody ↔
      ∃ c ∈ D, ∀ i : Fin d, (c i : ℝ) ≤ x i ∧ x i ≤ (c i : ℝ) + 1 := by
  simp [cubeBody]

@[simp] theorem cubeBody_bot (d : ℕ) : (⊥ : MultidimYoungDiagram d).cubeBody = ∅ := by
  ext x; simp [mem_cubeBody_iff]

theorem cubeBody_mono {d : ℕ} {D₁ D₂ : MultidimYoungDiagram d} (h : D₁ ≤ D₂) :
    D₁.cubeBody ⊆ D₂.cubeBody := fun _ hx ↦ by
  obtain ⟨c, hc, hbox⟩ := mem_cubeBody_iff.mp hx
  exact mem_cubeBody_iff.mpr ⟨c, h hc, hbox⟩

/-- The all-ones diagonal vector $(1, \dots, 1) \in \mathbb{R}^d$. -/
def diagVec (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))

@[simp] theorem diagVec_apply (d : ℕ) (i : Fin d) : diagVec d i = 1 := by rfl

/-- The Euclidean norm of `diagVec d` is $\sqrt{d}$. -/
theorem norm_diagVec (d : ℕ) : ‖diagVec d‖ = Real.sqrt d := by
  rw [PiLp.norm_eq_of_L2]; simp [diagVec]

theorem diagVec_ne_zero {d : ℕ} (hd : 0 < d) : diagVec d ≠ 0 := fun h ↦ by
  have := congrFun (congrArg WithLp.ofLp h) ⟨0, hd⟩; simp [diagVec] at this

/-- The unit diagonal vector $\mathbf{e}_d = d^{-1/2} (1, \dots, 1) \in \mathbb{R}^d$. -/
noncomputable def unitDiagVec (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (‖diagVec d‖)⁻¹ • diagVec d

theorem unitDiagVec_def (d : ℕ) : unitDiagVec d = (‖diagVec d‖)⁻¹ • diagVec d := by rfl

@[simp] theorem unitDiagVec_apply (d : ℕ) (i : Fin d) :
    unitDiagVec d i = (Real.sqrt d)⁻¹ := by simp [unitDiagVec, norm_diagVec]

/-- For $d > 0$, `unitDiagVec d` has unit Euclidean norm. -/
theorem norm_unitDiagVec {d : ℕ} (hd : 0 < d) : ‖unitDiagVec d‖ = 1 := by
  rw [unitDiagVec, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (diagVec_ne_zero hd))

/-- The $(d - 1)$-dimensional Euclidean hyperplane orthogonal to the diagonal vector
$\mathbf{1} \in \mathbb{R}^d$. -/
noncomputable def diagOrthHyperplane (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  (Submodule.span ℝ {diagVec d})ᗮ

theorem mem_diagOrthHyperplane_iff {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ diagOrthHyperplane d ↔ ∑ i : Fin d, u i = 0 := by
  rw [diagOrthHyperplane, Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp [PiLp.inner_apply]

/-- For $d > 0$, the orthogonal hyperplane `diagOrthHyperplane d` has real dimension $d - 1$. -/
theorem finrank_diagOrthHyperplane {d : ℕ} (hd : 0 < d) :
    Module.finrank ℝ (diagOrthHyperplane d) = d - 1 := by
  have hsum := (Submodule.span ℝ {diagVec d}).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (diagVec_ne_zero hd), finrank_euclideanSpace_fin] at hsum
  change 1 + Module.finrank ℝ (diagOrthHyperplane d) = d at hsum; omega

/-- The **hyperplane profile** of a $d$-dimensional Young diagram $D$ along the diagonal ray
$u + t\,\mathbf{e}_d$ ($t \ge 0$), defined as the maximal nonnegative parameter $t$ for which
$u + t\,\mathbf{e}_d$ lies in `D.cubeBody` (or $0$ if the ray misses `D.cubeBody`). -/
noncomputable def hyperplaneProfile {d : ℕ} (D : MultidimYoungDiagram d)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ({t : ℝ | 0 ≤ t ∧ u + t • unitDiagVec d ∈ D.cubeBody} ∪ {0})

theorem hyperplaneProfile_def {d : ℕ} (D : MultidimYoungDiagram d)
    (u : EuclideanSpace ℝ (Fin d)) :
    D.hyperplaneProfile u =
      sSup ({t : ℝ | 0 ≤ t ∧ u + t • unitDiagVec d ∈ D.cubeBody} ∪ {0}) := by rfl

/-- For $d > 0$, the diagonal-ray parameter set defining `hyperplaneProfile` is bounded above. -/
theorem bddAbove_hyperplaneProfile_set {d : ℕ} (hd : 0 < d) (D : MultidimYoungDiagram d)
    (u : EuclideanSpace ℝ (Fin d)) :
    BddAbove ({t : ℝ | 0 ≤ t ∧ u + t • unitDiagVec d ∈ D.cubeBody} ∪ {0}) := by
  let i0 : Fin d := ⟨0, hd⟩
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  refine ⟨max 0 (Real.sqrt d * ((D.volume : ℝ) + 1 - u i0)), ?_⟩
  rintro t (⟨_, hmem⟩ | rfl)
  · obtain ⟨c, hc, hbox⟩ := mem_cubeBody_iff.mp hmem
    have hci : (c i0 : ℝ) ≤ D.volume := by exact_mod_cast (D.lt_volume_of_mem hc i0).le
    have hupper := (hbox i0).2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitDiagVec_apply] at hupper
    have hmul : t * (Real.sqrt d)⁻¹ ≤ (D.volume : ℝ) + 1 - u i0 := by linarith
    have htle : t ≤ Real.sqrt d * ((D.volume : ℝ) + 1 - u i0) := by
      have := mul_le_mul_of_nonneg_left hmul hsqrt.le
      rwa [mul_comm t _, ← mul_assoc, mul_inv_cancel₀ hsqrt.ne', one_mul] at this
    exact le_trans htle (le_max_right _ _)
  · exact le_max_left _ _

/-- The hyperplane profile is nonnegative for every $d > 0$ and $u \in \mathbb{R}^d$. -/
theorem hyperplaneProfile_nonneg {d : ℕ} (hd : 0 < d) (D : MultidimYoungDiagram d)
    (u : EuclideanSpace ℝ (Fin d)) : 0 ≤ D.hyperplaneProfile u :=
  le_csSup (bddAbove_hyperplaneProfile_set hd D u) (Set.mem_union_right _ rfl)

/-- The empty diagram has identically zero hyperplane profile. -/
@[simp] theorem hyperplaneProfile_bot {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    (⊥ : MultidimYoungDiagram d).hyperplaneProfile u = 0 := by simp [hyperplaneProfile]

/-- The hyperplane profile is monotone with respect to diagram inclusion when $d > 0$. -/
theorem hyperplaneProfile_mono {d : ℕ} (hd : 0 < d) {D₁ D₂ : MultidimYoungDiagram d}
    (h : D₁ ≤ D₂) (u : EuclideanSpace ℝ (Fin d)) :
    D₁.hyperplaneProfile u ≤ D₂.hyperplaneProfile u := by
  refine csSup_le_csSup (bddAbove_hyperplaneProfile_set hd D₂ u)
    ⟨0, Set.mem_union_right _ rfl⟩ ?_
  rintro t (⟨ht0, hmem⟩ | rfl)
  · exact Set.mem_union_left _ ⟨ht0, cubeBody_mono h hmem⟩
  · exact Set.mem_union_right _ rfl

/-- At the origin $u = 0$, the single-box diagram `unitBox d` ($d > 0$) has hyperplane profile
equal to the main diagonal length $\sqrt{d}$ of the unit $d$-cube $[0, 1]^d$. -/
theorem hyperplaneProfile_unitBox_zero {d : ℕ} (hd : 0 < d) :
    (unitBox d).hyperplaneProfile 0 = Real.sqrt d := by
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, Set.mem_union_right _ rfl⟩ ?_
    rintro t (⟨_, hmem⟩ | rfl)
    · obtain ⟨c, hc, hbox⟩ := mem_cubeBody_iff.mp hmem
      rw [mem_unitBox] at hc; subst hc
      have hupper := (hbox ⟨0, hd⟩).2
      simp only [zero_add, PiLp.smul_apply, smul_eq_mul, unitDiagVec_apply, Pi.zero_apply,
        Nat.cast_zero] at hupper
      have := mul_le_mul_of_nonneg_left hupper hsqrt.le
      rwa [mul_comm t _, ← mul_assoc, mul_inv_cancel₀ hsqrt.ne', one_mul, mul_one] at this
    · exact hsqrt.le
  · refine le_csSup (bddAbove_hyperplaneProfile_set hd (unitBox d) 0) (Set.mem_union_left _ ?_)
    refine ⟨hsqrt.le, mem_cubeBody_iff.mpr ⟨0, mem_unitBox.mpr rfl, fun i ↦ ?_⟩⟩
    simp [mul_inv_cancel₀ hsqrt.ne']

/-- The **$45^\circ$ Vershik–Kerov isometric linear equivalence** on $\mathbb{R}^2$ sending
$(x_0, x_1)$ to $((x_0 - x_1)/\sqrt{2}, (x_0 + x_1)/\sqrt{2})$. -/
noncomputable def vershikKerovIso2D :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let s : ℝ := Real.sqrt 2
  have hs0 : s ≠ 0 := by positivity
  have hsSq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let toLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![(x 0 - x 1) / s, (x 0 + x 1) / s]
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
      map_smul' := fun r x ↦ by
        ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring }
  let invLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun y ↦ WithLp.toLp 2 ![(y 0 + y 1) / s, (y 1 - y 0) / s]
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
      map_smul' := fun r x ↦ by
        ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring }
  let eqv : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofLinearMap toLin invLin
      (LinearMap.ext fun y ↦ by
        ext i; fin_cases i
        · change ((y 0 + y 1) / s - (y 1 - y 0) / s) / s = y 0
          field_simp [hs0]; rw [hsSq]; ring
        · change ((y 0 + y 1) / s + (y 1 - y 0) / s) / s = y 1
          field_simp [hs0]; rw [hsSq]; ring)
      (LinearMap.ext fun x ↦ by
        ext i; fin_cases i
        · change ((x 0 - x 1) / s + (x 0 + x 1) / s) / s = x 0
          field_simp [hs0]; rw [hsSq]; ring
        · change ((x 0 + x 1) / s - (x 0 - x 1) / s) / s = x 1
          field_simp [hs0]; rw [hsSq]; ring)
  { toLinearEquiv := eqv
    norm_map' := fun x ↦ by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      congr 1
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      change ((x 0 - x 1) / s) ^ 2 + ((x 0 + x 1) / s) ^ 2 = x 0 ^ 2 + x 1 ^ 2
      field_simp [hs0]; rw [hsSq]; ring }

@[simp] theorem vershikKerovIso2D_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    vershikKerovIso2D x 0 = (x 0 - x 1) / Real.sqrt 2 := by rfl

@[simp] theorem vershikKerovIso2D_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    vershikKerovIso2D x 1 = (x 0 + x 1) / Real.sqrt 2 := by rfl

@[simp] theorem vershikKerovIso2D_symm_apply_zero (y : EuclideanSpace ℝ (Fin 2)) :
    vershikKerovIso2D.symm y 0 = (y 0 + y 1) / Real.sqrt 2 := by rfl

@[simp] theorem vershikKerovIso2D_symm_apply_one (y : EuclideanSpace ℝ (Fin 2)) :
    vershikKerovIso2D.symm y 1 = (y 1 - y 0) / Real.sqrt 2 := by rfl

/-- `vershikKerovIso2D` maps the unit diagonal vector `unitDiagVec 2` to $(0, 1)$. -/
theorem vershikKerovIso2D_unitDiagVec :
    vershikKerovIso2D (unitDiagVec 2) = WithLp.toLp 2 ![0, 1] := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  ext i; fin_cases i
  · change vershikKerovIso2D (unitDiagVec 2) 0 = 0; simp
  · change vershikKerovIso2D (unitDiagVec 2) 1 = 1
    rw [vershikKerovIso2D_apply_one, unitDiagVec_apply, unitDiagVec_apply]
    simp only [Nat.cast_ofNat]
    field_simp [hs]; rw [Real.sq_sqrt (by norm_num)]; ring

end EuclideanGeometry

/-! ### Discrete diagonal-ray lengths on `MultidimYoungDiagram` -/

section DiagRay

variable {d : ℕ}

/-- The finite set of nonnegative diagonal steps $k \in \mathbb{N}$ along the ray
$b + k\,\mathbf{1} \in D$ starting from $b \in \mathbb{N}^d$. -/
def diagRaySlice (D : MultidimYoungDiagram d) (b : Fin d → ℕ) : Finset ℕ :=
  (Finset.range (D.volume + 1)).filter fun k ↦ (fun i ↦ b i + k) ∈ D

@[simp] theorem mem_diagRaySlice {D : MultidimYoungDiagram d} {b : Fin d → ℕ} {k : ℕ}
    (hd : 0 < d) : k ∈ D.diagRaySlice b ↔ (fun i ↦ b i + k) ∈ D := by
  simp only [diagRaySlice, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro hmem
  have hlt := D.lt_volume_of_mem hmem ⟨0, hd⟩; omega

/-- The discrete diagonal-ray length of $D$ starting at $b \in \mathbb{N}^d$, counting lattice
points $b + k\,\mathbf{1} \in D$ ($k \ge 0$). -/
def diagRayLength (D : MultidimYoungDiagram d) (b : Fin d → ℕ) : ℕ :=
  (D.diagRaySlice b).card

theorem diagRayLength_def (D : MultidimYoungDiagram d) (b : Fin d → ℕ) :
    D.diagRayLength b = (D.diagRaySlice b).card := by rfl

/-- `diagRayLength` is always nonnegative. -/
theorem diagRayLength_nonneg (D : MultidimYoungDiagram d) (b : Fin d → ℕ) :
    0 ≤ D.diagRayLength b := Nat.zero_le _

/-- Monotonicity of `diagRayLength` with respect to diagram inclusion. -/
theorem diagRayLength_mono {D₁ D₂ : MultidimYoungDiagram d} (hd : 0 < d) (h : D₁ ≤ D₂)
    (b : Fin d → ℕ) : D₁.diagRayLength b ≤ D₂.diagRayLength b :=
  Finset.card_le_card fun _ hk ↦ (mem_diagRaySlice hd).mpr (h ((mem_diagRaySlice hd).mp hk))

@[simp] theorem diagRayLength_bot (b : Fin d → ℕ) :
    (⊥ : MultidimYoungDiagram d).diagRayLength b = 0 := by simp [diagRayLength, diagRaySlice]

/-- At the origin $b = 0$, the single-box diagram `unitBox d` ($d > 0$) has diagonal-ray length
$1$. -/
theorem diagRayLength_unitBox_zero {d : ℕ} (hd : 0 < d) :
    (unitBox d).diagRayLength 0 = 1 := by
  have hEq : (unitBox d).diagRaySlice 0 = {0} := by
    ext k
    rw [mem_diagRaySlice hd, mem_unitBox, Finset.mem_singleton]
    refine ⟨fun h ↦ by simpa using congrFun h ⟨0, hd⟩, ?_⟩
    rintro rfl; funext i; simp
  rw [diagRayLength, hEq, Finset.card_singleton]

/-- Weight-averaged discrete diagonal-ray length $\sum_{D \in S} w(D)\,L_D(b)$ over a finite
ensemble of $d$-dimensional Young diagrams. -/
def averageDiagRayLength {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (diag : ι → MultidimYoungDiagram d) (b : Fin d → ℕ) : ℝ :=
  ∑ i ∈ S, w i * ((diag i).diagRayLength b : ℝ)

theorem averageDiagRayLength_def {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (diag : ι → MultidimYoungDiagram d) (b : Fin d → ℕ) :
    averageDiagRayLength S w diag b = ∑ i ∈ S, w i * ((diag i).diagRayLength b : ℝ) := by rfl

end DiagRay

end MultidimYoungDiagram

/-! ### Discrete row-shape functions on `YoungDiagram` -/

namespace YoungDiagram

/-- The piecewise-constant **row-shape function** $x \mapsto \mu_{\lfloor x \rfloor}$ of a
$2$-dimensional Young diagram $\mu$, vanishing on $(-\infty, 0)$. -/
noncomputable def rowShapeFun (μ : YoungDiagram) (x : ℝ) : ℝ :=
  if 0 ≤ x then (μ.rowLen ⌊x⌋₊ : ℝ) else 0

theorem rowShapeFun_def (μ : YoungDiagram) (x : ℝ) :
    μ.rowShapeFun x = if 0 ≤ x then (μ.rowLen ⌊x⌋₊ : ℝ) else 0 := by rfl

@[simp] theorem rowShapeFun_of_neg (μ : YoungDiagram) {x : ℝ} (hx : x < 0) :
    μ.rowShapeFun x = 0 := by
  rw [rowShapeFun, ite_eq_right_iff]; exact fun hle ↦ absurd hx (not_lt.mpr hle)

@[simp] theorem rowShapeFun_natCast (μ : YoungDiagram) (i : ℕ) :
    μ.rowShapeFun (i : ℝ) = (μ.rowLen i : ℝ) := by
  simp [rowShapeFun, Nat.cast_nonneg, Nat.floor_natCast]

@[simp] theorem rowShapeFun_bot (x : ℝ) : (⊥ : YoungDiagram).rowShapeFun x = 0 := by
  simp [rowShapeFun]

/-- The row-shape function is everywhere nonnegative. -/
theorem rowShapeFun_nonneg (μ : YoungDiagram) (x : ℝ) : 0 ≤ μ.rowShapeFun x := by
  rw [rowShapeFun]; split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

/-- The row-shape function is weakly decreasing (antitone) on $[0, \infty)$. -/
theorem rowShapeFun_antitoneOn (μ : YoungDiagram) :
    AntitoneOn μ.rowShapeFun (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  rw [rowShapeFun, rowShapeFun, ite_eq_left_iff.mpr fun h ↦ absurd hy h,
    ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  exact_mod_cast μ.rowLen_anti _ _ (Nat.floor_mono hxy)

/-- Summing `μ.rowShapeFun i` over $0 \le i < N$ recovers $|\mu|$ whenever $N \ge \mu'_0$. -/
theorem sum_range_rowShapeFun_eq_card (μ : YoungDiagram) {N : ℕ} (hN : μ.colLen 0 ≤ N) :
    ∑ i ∈ Finset.range N, μ.rowShapeFun (i : ℝ) = (μ.card : ℝ) := by
  simp only [rowShapeFun_natCast]
  exact_mod_cast (μ.card_eq_sum_range_rowLen hN).symm

/-- The **$s$-rescaled row-shape function** $x \mapsto s^{-1}\,\mu_{\lfloor s x \rfloor}$
(vanishing for $s \le 0$ or $x < 0$). -/
noncomputable def scaledRowShapeFun (μ : YoungDiagram) (s x : ℝ) : ℝ :=
  if 0 < s then s⁻¹ * μ.rowShapeFun (s * x) else 0

theorem scaledRowShapeFun_def (μ : YoungDiagram) (s x : ℝ) :
    μ.scaledRowShapeFun s x = if 0 < s then s⁻¹ * μ.rowShapeFun (s * x) else 0 := by rfl

theorem scaledRowShapeFun_nonneg (μ : YoungDiagram) (s x : ℝ) :
    0 ≤ μ.scaledRowShapeFun s x := by
  rw [scaledRowShapeFun]; split_ifs with hs
  · exact mul_nonneg (inv_nonneg.mpr hs.le) (μ.rowShapeFun_nonneg _)
  · exact le_rfl

theorem scaledRowShapeFun_antitoneOn (μ : YoungDiagram) (s : ℝ) :
    AntitoneOn (μ.scaledRowShapeFun s) (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  rw [scaledRowShapeFun, scaledRowShapeFun]; split_ifs with hs
  · exact mul_le_mul_of_nonneg_left
      (μ.rowShapeFun_antitoneOn (mul_nonneg hs.le hx) (mul_nonneg hs.le hy)
        (mul_le_mul_of_nonneg_left hxy hs.le)) (inv_nonneg.mpr hs.le)
  · exact le_rfl

/-- Weight-averaged row-shape function $\sum_{i \in S} w(i)\,\mu_i(\cdot)$ over a finite ensemble
of $2$-dimensional Young diagrams. -/
noncomputable def averageRowShapeFun {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (diag : ι → YoungDiagram) (x : ℝ) : ℝ :=
  ∑ i ∈ S, w i * (diag i).rowShapeFun x

theorem averageRowShapeFun_def {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (diag : ι → YoungDiagram) (x : ℝ) :
    averageRowShapeFun S w diag x = ∑ i ∈ S, w i * (diag i).rowShapeFun x := by rfl

theorem averageRowShapeFun_nonneg {ι : Type*} {S : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (diag : ι → YoungDiagram) (x : ℝ) :
    0 ≤ averageRowShapeFun S w diag x :=
  Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) ((diag i).rowShapeFun_nonneg x)

theorem averageRowShapeFun_antitoneOn {ι : Type*} {S : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (diag : ι → YoungDiagram) :
    AntitoneOn (averageRowShapeFun S w diag) (Set.Ici (0 : ℝ)) :=
  fun _ hx _ hy hxy ↦ Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_left ((diag i).rowShapeFun_antitoneOn hx hy hxy) (hw i hi)

end YoungDiagram
