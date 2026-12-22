module

public import PaperLib.Topology.BorsukUlam.SphereLabeling

/-!
# Kuhn–Freudenthal Cubical Triangulation, Ky Fan Parity, and General-Dimension Borsuk–Ulam

This module completes the proof of the general-dimension Borsuk–Ulam theorem (`borsukUlamFor` and
`no_antipodal_map_sphere_succ`) for all dimensions $m \in \mathbb{N}$ via the Kuhn–Freudenthal
simplicial subdivision of $[-N, N]^k$ and discrete Ky Fan–Tucker $\mathbb{Z}/2\mathbb{Z}$
alternating-chain parity induction:

1. Kuhn $k$-simplices (`AntipodalSphere.kuhnVertex`), coordinate-stabilizer permutations
   (`AntipodalSphere.permCastSucc`), cubical grids (`AntipodalSphere.cubeGrid`), scaled grid
   embeddings (`AntipodalSphere.scaleGrid`), and induced sphere grid labels
   (`AntipodalSphere.gridLabel`), together with internal facet swap cancellation, cyclic boundary
   shifts, lateral face degeneracy, and antipodal top/bottom face involution.
2. The total Kuhn–Freudenthal alternating parity sum (`AntipodalSphere.kuhnParitySum`), inductive
   boundary reduction proving `kuhnParitySum = 1` in $\mathbb{Z}/2\mathbb{Z}$
   (`AntipodalSphere.kuhnParitySum_eq_one`), uniform-continuity mesh selection on $[-1, 1]^n$
   (`AntipodalSphere.exists_grid_no_complementary_labels`), and the unconditional Borsuk–Ulam
   theorem $S^m \not\to_{\mathbb{Z}/2\mathbb{Z}} S^{m-1}$ (`no_antipodal_map_sphere_succ`,
   `AntipodalSphere.borsukUlamFor`) in every dimension $m \in \mathbb{N}$.

## Main declarations

* `AntipodalSphere.kuhnVertex`, `AntipodalSphere.permCastSucc`, `AntipodalSphere.cubeGrid`,
  `AntipodalSphere.scaleGrid`, and `AntipodalSphere.gridLabel`: Kuhn–Freudenthal cubical
  subdivision of $[-N, N]^k$ and induced sphere grid labeling.
* `AntipodalSphere.kuhnParitySum`, `AntipodalSphere.kuhnParitySum_succ`, and
  `AntipodalSphere.kuhnParitySum_eq_one`: total $\mathbb{Z}/2\mathbb{Z}$ alternating-simplex parity
  sum and inductive boundary reduction showing it equals $1 \in \mathbb{Z}/2\mathbb{Z}$.
* `no_antipodal_map_sphere_succ` and `AntipodalSphere.borsukUlamFor` (exported as `borsukUlamFor`):
  unconditional Borsuk–Ulam non-existence theorem $S^m \not\to_{\mathbb{Z}/2\mathbb{Z}} S^{m-1}$
  for every $m \in \mathbb{N}$.
-/

@[expose] public section

section KuhnCubicalSubdivision

namespace AntipodalSphere

/-- `kuhnVertex b π i` is the `i`-th vertex (`i : Fin (k + 1)`) of the Kuhn `k`-simplex with
basepoint `b : Fin k → ℤ` and step-order permutation `π : Equiv.Perm (Fin k)`. -/
def kuhnVertex {k : ℕ} (b : Fin k → ℤ) (π : Equiv.Perm (Fin k)) (i : Fin (k + 1)) (c : Fin k) :
    ℤ :=
  b c + if (π c).val < i.val then 1 else 0

lemma kuhnVertex_def {k : ℕ} (b : Fin k → ℤ) (π : Equiv.Perm (Fin k)) (i : Fin (k + 1))
    (c : Fin k) : kuhnVertex b π i c = b c + if (π c).val < i.val then 1 else 0 := rfl

/-- The initial (`0`-th) vertex of the Kuhn simplex `(b, π)` is the basepoint `b`. -/
@[simp, grind =]
lemma kuhnVertex_zero {k : ℕ} (b : Fin k → ℤ) (π : Equiv.Perm (Fin k)) : kuhnVertex b π 0 = b := by
  ext c; simp [kuhnVertex]

/-- Any two vertices of the same Kuhn `k`-simplex `(b, π)` differ by at most `1` in each
coordinate. -/
lemma abs_kuhnVertex_sub_le_one {k : ℕ} (b : Fin k → ℤ) (π : Equiv.Perm (Fin k))
    (i₁ i₂ : Fin (k + 1)) (c : Fin k) : |kuhnVertex b π i₁ c - kuhnVertex b π i₂ c| ≤ 1 := by
  rw [abs_le]; unfold kuhnVertex; split_ifs <;> omega

/-- Post-composing `π : Equiv.Perm (Fin (m + 1))` with the adjacent transposition
`Equiv.swap r.castSucc r.succ` leaves the interior facet `r.castSucc.succ.succAbove` of
`kuhnVertex b π` unchanged. -/
lemma kuhnVertex_swap_succAbove {m : ℕ} (b : Fin (m + 1) → ℤ)
    (π : Equiv.Perm (Fin (m + 1))) (r : Fin m) :
    kuhnVertex b (π.trans (Equiv.swap r.castSucc r.succ)) ∘ r.castSucc.succ.succAbove =
      kuhnVertex b π ∘ r.castSucc.succ.succAbove := by
  ext i c
  simp only [Function.comp_apply, kuhnVertex, Equiv.trans_apply, Equiv.swap_apply_def,
    Fin.succAbove]
  split_ifs <;> simp_all only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.lt_def] <;> omega

/-- Any `ZMod 2`-valued function on `Equiv.Perm (Fin (m + 1))` invariant under right-composition
with `Equiv.swap r.castSucc r.succ` sums to `0`. -/
lemma sum_perm_zmod2_eq_zero_of_swap {m : ℕ} (r : Fin m)
    (f : Equiv.Perm (Fin (m + 1)) → ZMod 2)
    (hf : ∀ π, f (π.trans (Equiv.swap r.castSucc r.succ)) = f π) :
    ∑ π : Equiv.Perm (Fin (m + 1)), f π = 0 := by
  classical
  let P : Equiv.Perm (Fin (m + 1)) → Prop := fun π ↦ π.symm r.castSucc < π.symm r.succ
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have heq : (∑ π ∈ Finset.univ.filter P, f π) =
      ∑ π ∈ Finset.univ.filter (fun π ↦ ¬ P π), f π := by
    refine Finset.sum_bij (fun π _ ↦ π.trans (Equiv.swap r.castSucc r.succ)) ?_ ?_ ?_
      (fun π _ ↦ (hf π).symm)
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp [P] at hπ ⊢
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact asymm hπ.2
    · intro π₁ _ π₂ _ h
      simpa [Equiv.trans_assoc] using congrArg (fun σ ↦ σ.trans (Equiv.swap r.castSucc r.succ)) h
    · intro π hπ
      rw [Finset.mem_filter] at hπ
      refine ⟨π.trans (Equiv.swap r.castSucc r.succ), ?_, by simp [Equiv.trans_assoc]⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp [P] at hπ ⊢
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact lt_of_le_of_ne (not_lt.mp hπ.2) (π.symm.injective.ne r.castSucc_lt_succ.ne).symm
  rw [heq, CharTwo.add_self_eq_zero]

/-- Rotating `π : Equiv.Perm (Fin (m + 1))` by `finRotate (m + 1)` identifies the `Fin.succ` facet
of `(b, π.trans (finRotate (m + 1)))` with the `Fin.castSucc` facet of
`(b + Pi.single (π.symm (Fin.last m)) 1, π)`. -/
lemma kuhnVertex_finRotate_succ {m : ℕ} (b : Fin (m + 1) → ℤ) (π : Equiv.Perm (Fin (m + 1))) :
    kuhnVertex b (π.trans (finRotate (m + 1))) ∘ Fin.succ =
      kuhnVertex (b + Pi.single (π.symm (Fin.last m)) 1) π ∘ Fin.castSucc := by
  ext i c
  simp only [Function.comp_apply, kuhnVertex, Equiv.trans_apply, Pi.add_apply, Fin.val_succ,
    Fin.val_castSucc]
  by_cases hc : c = π.symm (Fin.last m)
  · subst hc
    simp only [Equiv.apply_symm_apply, finRotate_last, Fin.val_zero, Pi.single_eq_same,
      Fin.val_last, Nat.succ_pos _, not_lt.mpr (Nat.le_of_lt_succ i.isLt), ↓reduceIte, add_zero]
  · have hne : π c ≠ Fin.last m := fun h ↦ hc (π.eq_symm_apply.mpr h)
    simp only [Pi.single_eq_of_ne hc, coe_finRotate_of_ne_last hne, add_zero]
    split_ifs <;> omega

/-- `permCastSucc π` embeds `Equiv.Perm (Fin m)` into `Equiv.Perm (Fin (m + 1))` by fixing
`Fin.last m` and acting via `Fin.castSucc` on `Fin m`. -/
def permCastSucc {m : ℕ} (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases (Fin.last m) (fun i ↦ (π i).castSucc)
  invFun := Fin.lastCases (Fin.last m) (fun i ↦ (π.symm i).castSucc)
  left_inv i := by refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  right_inv i := by refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- `permCastSucc π` fixes `Fin.last m`. -/
@[simp, grind =]
lemma permCastSucc_last {m : ℕ} (π : Equiv.Perm (Fin m)) :
    permCastSucc π (Fin.last m) = Fin.last m := by simp [permCastSucc]

/-- `permCastSucc π` acts on `i.castSucc` as `(π i).castSucc`. -/
@[simp, grind =]
lemma permCastSucc_castSucc {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin m) :
    permCastSucc π i.castSucc = (π i).castSucc := by simp [permCastSucc]

/-- `(permCastSucc π).symm` fixes `Fin.last m`. -/
@[simp, grind =]
lemma permCastSucc_symm_last {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (permCastSucc π).symm (Fin.last m) = Fin.last m := by simp [permCastSucc]

/-- `(permCastSucc π).symm` acts on `i.castSucc` as `(π.symm i).castSucc`. -/
@[simp, grind =]
lemma permCastSucc_symm_castSucc {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin m) :
    (permCastSucc π).symm i.castSucc = (π.symm i).castSucc := by simp [permCastSucc]

/-- The stabilizer embedding `permCastSucc : Equiv.Perm (Fin m) → Equiv.Perm (Fin (m + 1))` is
injective. -/
lemma permCastSucc_injective {m : ℕ} : Function.Injective (permCastSucc (m := m)) := fun _ _ h ↦ by
  ext i : 1; simpa using congrFun (congrArg DFunLike.coe h) i.castSucc

/-- Any permutation `π : Equiv.Perm (Fin (m + 1))` fixing `Fin.last m` sends `i.castSucc` into
`{0, ..., m - 1}`. -/
lemma val_apply_castSucc_lt {m : ℕ} {π : Equiv.Perm (Fin (m + 1))}
    (h : π (Fin.last m) = Fin.last m) (i : Fin m) : (π i.castSucc).val < m :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (π i.castSucc).isLt)
    (Fin.val_ne_of_ne fun heq ↦ (Fin.castSucc_lt_last i).ne (π.injective (heq.trans h.symm)))

/-- Every permutation `π : Equiv.Perm (Fin (m + 1))` with `π.symm (Fin.last m) = Fin.last m` lies in
the image of `AntipodalSphere.permCastSucc`. -/
lemma exists_permCastSucc_of_symm_last {m : ℕ} {π : Equiv.Perm (Fin (m + 1))}
    (h : π.symm (Fin.last m) = Fin.last m) :
    ∃ π' : Equiv.Perm (Fin m), permCastSucc π' = π := by
  have h' : π (Fin.last m) = Fin.last m := (π.symm_apply_eq.mp h).symm
  refine ⟨{ toFun := fun i ↦ ⟨(π i.castSucc).val, val_apply_castSucc_lt h' i⟩
            invFun := fun i ↦ ⟨(π.symm i.castSucc).val, val_apply_castSucc_lt h i⟩
            left_inv := fun i ↦ by ext; simp
            right_inv := fun i ↦ by ext; simp }, ?_⟩
  ext x; refine Fin.lastCases ?_ (fun i ↦ ?_) x <;> simp [h']

/-- A `ZMod 2`-valued sum over `Equiv.Perm (Fin (m + 1))` whose summand vanishes whenever
`π.symm (Fin.last m) ≠ Fin.last m` reduces to a sum over `Equiv.Perm (Fin m)` along
`AntipodalSphere.permCastSucc`. -/
lemma sum_perm_zmod2_eq_sum_permCastSucc {m : ℕ} (f : Equiv.Perm (Fin (m + 1)) → ZMod 2)
    (hf : ∀ π : Equiv.Perm (Fin (m + 1)), π.symm (Fin.last m) ≠ Fin.last m → f π = 0) :
    ∑ π : Equiv.Perm (Fin (m + 1)), f π = ∑ π' : Equiv.Perm (Fin m), f (permCastSucc π') := by
  classical
  rw [← Finset.sum_image (fun _ _ _ _ h ↦ permCastSucc_injective h)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun π _ hnot ↦ hf π fun h ↦ hnot ?_).symm
  obtain ⟨π', rfl⟩ := exists_permCastSucc_of_symm_last h
  exact Finset.mem_image_of_mem permCastSucc (Finset.mem_univ π')

/-- Evaluating `kuhnVertex (Fin.snoc b' s) (permCastSucc π')` at `i.castSucc` slices at height `s`
as `Fin.snoc (kuhnVertex b' π' i) s`. -/
@[simp, grind =]
lemma kuhnVertex_snoc_permCastSucc {m : ℕ} (b' : Fin m → ℤ) (s : ℤ)
    (π' : Equiv.Perm (Fin m)) (i : Fin (m + 1)) :
    kuhnVertex (Fin.snoc b' s) (permCastSucc π') i.castSucc = Fin.snoc (kuhnVertex b' π' i) s := by
  ext c; refine Fin.lastCases ?_ (fun j ↦ ?_) c
  · simp [kuhnVertex, not_lt.mpr (Nat.le_of_lt_succ i.isLt)]
  · simp [kuhnVertex]

/-- Negating the `i`-th vertex of the Kuhn `m`-simplex `(b', π')` equals the `i.rev`-th vertex of
`(-b' - 1, π'.trans Fin.revPerm)`. -/
lemma neg_kuhnVertex_eq_rev {m : ℕ} (b' : Fin m → ℤ) (π' : Equiv.Perm (Fin m)) (i : Fin (m + 1)) :
    -kuhnVertex b' π' i = kuhnVertex (-b' - 1) (π'.trans Fin.revPerm) i.rev := by
  ext c
  simp only [Pi.neg_apply, kuhnVertex, Pi.sub_apply, Pi.one_apply, Equiv.trans_apply,
    Fin.revPerm_apply, Fin.val_rev]
  have h1 := (π' c).isLt; have h2 := i.isLt
  split_ifs <;> omega

/-- `cubeGrid k N` is the cubical grid `{-N, ..., N - 1}^k` of basepoints of Kuhn `k`-simplices
subdividing `[-N, N]^k`. -/
def cubeGrid (k : ℕ) (N : ℤ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset (fun _ : Fin k ↦ Finset.Ico (-N) N)

lemma cubeGrid_def (k : ℕ) (N : ℤ) :
    cubeGrid k N = Fintype.piFinset (fun _ : Fin k ↦ Finset.Ico (-N) N) := rfl

/-- A point `b : Fin k → ℤ` belongs to `cubeGrid k N` if and only if `-N ≤ b c ∧ b c < N` for every
coordinate `c : Fin k`. -/
@[simp, grind =]
lemma mem_cubeGrid {k : ℕ} {N : ℤ} {b : Fin k → ℤ} :
    b ∈ cubeGrid k N ↔ ∀ c : Fin k, -N ≤ b c ∧ b c < N := by
  simp [cubeGrid]

/-- In dimension `0`, `cubeGrid 0 N` is `Finset.univ`. -/
@[simp, grind =]
lemma cubeGrid_zero (N : ℤ) : cubeGrid 0 N = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun _ ↦ mem_cubeGrid.mpr fun c ↦ c.elim0

/-- Slicing `cubeGrid (m + 1) N` along coordinate `c₀` decomposes a `ZMod 2` sum over
`cubeGrid (m + 1) N` into `cubeGrid m N` and `Finset.Ico (-N) N` via `c₀.insertNth`. -/
lemma sum_cubeGrid_insertNth {m : ℕ} (N : ℤ) (c₀ : Fin (m + 1)) (F : (Fin (m + 1) → ℤ) → ZMod 2) :
    ∑ b ∈ cubeGrid (m + 1) N, F b =
      ∑ b' ∈ cubeGrid m N, ∑ t ∈ Finset.Ico (-N) N, F (c₀.insertNth t b') := by
  rw [← Finset.sum_product_right']
  symm
  refine Finset.sum_bij' (fun p _ ↦ c₀.insertNth p.1 p.2) (fun b _ ↦ (b c₀, c₀.removeNth b))
    ?_ ?_ (fun p _ ↦ by ext <;> simp) (fun b _ ↦ Fin.insertNth_self_removeNth c₀ b)
    (fun _ _ ↦ rfl)
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Ico, mem_cubeGrid] at hp ⊢
    exact fun c ↦ Fin.succAboveCases c₀ (by simpa using hp.1) (fun i ↦ by simpa using hp.2 i) c
  · intro b hb
    simp only [Finset.mem_product, Finset.mem_Ico, mem_cubeGrid] at hb ⊢
    exact ⟨hb c₀, fun i ↦ hb (c₀.succAbove i)⟩

/-- Adding `Pi.single c₀ 1` to `c₀.insertNth t b'` increments the inserted coordinate to `t + 1`. -/
lemma insertNth_add_single {m : ℕ} (c₀ : Fin (m + 1)) (t : ℤ) (b' : Fin m → ℤ) :
    c₀.insertNth (α := fun _ ↦ ℤ) t b' + Pi.single c₀ 1 =
      c₀.insertNth (α := fun _ ↦ ℤ) (t + 1) b' := by
  ext c; refine Fin.succAboveCases c₀ (by simp) (fun i ↦ by simp [Fin.succAbove_ne]) c

/-- For any `g : ℤ → ZMod 2` and `a ≤ b`, the telescoping sum
`∑ t ∈ Finset.Ico a b, (g t + g (t + 1))` in `ZMod 2` equals `g a + g b`. -/
lemma sum_Ico_zmod2_add_succ (g : ℤ → ZMod 2) {a b : ℤ} (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, (g t + g (t + 1)) = g a + g b := by
  have haux : ∀ k : ℕ, ∑ t ∈ Finset.Ico a (a + k), (g t + g (t + 1)) = g a + g (a + k) := by
    intro k
    induction k with
    | zero => simp [CharTwo.add_self_eq_zero]
    | succ k ih =>
      have h1 : a + ↑(k + 1) = a + ↑k + 1 := by push_cast; ring
      have hIco : Finset.Ico a (a + ↑k + 1) = insert (a + ↑k) (Finset.Ico a (a + ↑k)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [h1, hIco, Finset.sum_insert (by simp), ih]
      generalize g a = x, g (a + ↑k) = y, g (a + ↑k + 1) = z
      revert x y z; decide
  have heq : b = a + (b - a).toNat := by omega
  rw [heq, haux]

/-- `scaleGrid hN x` scales an integer grid point `x : Fin k → ℤ` by `1 / (N : ℝ)` into `ℝ^k`
for `1 ≤ N`. -/
noncomputable def scaleGrid {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (x : Fin k → ℤ) : Fin k → ℝ :=
  let uN : ℝˣ := Units.mk0 (N : ℝ) (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN))
  fun c ↦ (x c : ℝ) / (uN : ℝ)

lemma scaleGrid_def {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (x : Fin k → ℤ) :
    scaleGrid hN x = fun c ↦ (x c : ℝ) / (N : ℝ) := rfl

/-- Evaluating `scaleGrid hN x` at coordinate `c` divides `x c` by `N`. -/
@[simp, grind =]
lemma scaleGrid_apply {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (x : Fin k → ℤ) (c : Fin k) :
    scaleGrid hN x c = (Int.cast (x c) : ℝ) / (Nat.cast N : ℝ) := rfl

/-- Scaling an integer grid point commutes with negation: `scaleGrid hN (-x) = -scaleGrid hN x`. -/
@[simp, grind =]
lemma scaleGrid_neg {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (x : Fin k → ℤ) :
    scaleGrid hN (-x) = -scaleGrid hN x := by ext c; simp [neg_div]

/-- Scaling `Fin.snoc x s` appends `(s : ℝ) / (N : ℝ)` to `scaleGrid hN x`. -/
@[simp, grind =]
lemma scaleGrid_snoc {N : ℕ} (hN : 1 ≤ N) {m : ℕ} (x : Fin m → ℤ) (s : ℤ) :
    scaleGrid hN (Fin.snoc x s) =
      Fin.snoc (scaleGrid hN x) ((Int.cast s : ℝ) / (Nat.cast N : ℝ)) := by
  ext c; refine Fin.lastCases ?_ (fun i ↦ ?_) c <;> simp

/-- `gridLabel hn F hN` is the discrete signed coordinate label on the integer grid `Fin k → ℤ`
induced by an antipodal map `F : AntipodalSphere (k + 1) → AntipodalSphere n` via
`cubeToSphere k ∘ scaleGrid hN`. -/
noncomputable def gridLabel {n k : ℕ} (hn : 0 < n)
    (F : AntipodalSphere (k + 1) → AntipodalSphere n) {N : ℕ} (hN : 1 ≤ N) (x : Fin k → ℤ) :
    Fin n × Bool :=
  sphereLabel hn (F (cubeToSphere k (scaleGrid hN x)))

lemma gridLabel_def {n k : ℕ} (hn : 0 < n)
    (F : AntipodalSphere (k + 1) → AntipodalSphere n) {N : ℕ} (hN : 1 ≤ N) (x : Fin k → ℤ) :
    gridLabel hn F hN x = sphereLabel hn (F (cubeToSphere k (scaleGrid hN x))) := rfl

/-- The coordinate component of `gridLabel hn F hN x` is `sphereLabelCoord` of the mapped grid
point. -/
@[simp, grind =]
lemma gridLabel_fst {n k : ℕ} (hn : 0 < n)
    (F : AntipodalSphere (k + 1) → AntipodalSphere n) {N : ℕ} (hN : 1 ≤ N) (x : Fin k → ℤ) :
    (gridLabel hn F hN x).1 = sphereLabelCoord hn (F (cubeToSphere k (scaleGrid hN x))) := rfl

/-- The sign component of `gridLabel hn F hN x` is `sphereLabelSign` of the mapped grid point. -/
@[simp, grind =]
lemma gridLabel_snd {n k : ℕ} (hn : 0 < n)
    (F : AntipodalSphere (k + 1) → AntipodalSphere n) {N : ℕ} (hN : 1 ≤ N) (x : Fin k → ℤ) :
    (gridLabel hn F hN x).2 = sphereLabelSign hn (F (cubeToSphere k (scaleGrid hN x))) := rfl

/-- When `π : Equiv.Perm (Fin (m + 1))` satisfies `π.symm (Fin.last m) ≠ Fin.last m`, there is an
adjacent vertex pair `r.castSucc.castSucc` and `r.succ.castSucc` in the last facet whose initial
`m` coordinates under `kuhnVertex b π` coincide. -/
lemma exists_init_kuhnVertex_eq_of_symm_last_ne {m : ℕ} (b : Fin (m + 1) → ℤ)
    {π : Equiv.Perm (Fin (m + 1))} (hπ : π.symm (Fin.last m) ≠ Fin.last m) :
    ∃ r : Fin m, Fin.init (kuhnVertex b π r.castSucc.castSucc) =
      Fin.init (kuhnVertex b π r.succ.castSucc) := by
  have hne : π (Fin.last m) ≠ Fin.last m := fun h ↦ hπ (π.symm_apply_eq.mpr h.symm)
  have hlt : (π (Fin.last m)).val < m :=
    Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (π (Fin.last m)).isLt) (Fin.val_ne_of_ne hne)
  refine ⟨⟨(π (Fin.last m)).val, hlt⟩, ?_⟩
  ext j
  simp only [Fin.init, kuhnVertex, Fin.val_castSucc, Fin.val_succ]
  have hj := Fin.val_ne_of_ne (π.injective.ne (Fin.castSucc_lt_last j).ne)
  split_ifs <;> omega

/-- On a lateral boundary face `s ∈ {-N, N}` in coordinate `c₀ = π.symm (Fin.last m) ≠ Fin.last m`
with `N ≥ 1`, `cubeToSphere (m + 1)` collapses two vertices of the last facet to the same sphere
point, so `labelAltZMod2 b` vanishes. -/
lemma labelAltZMod2_insertNth_castSucc_eq_zero {n m : ℕ} (hn : 0 < n)
    (F : AntipodalSphere (m + 2) → AntipodalSphere n) {N : ℕ} (hN : 1 ≤ N)
    (b : Bool) (b' : Fin m → ℤ) {π : Equiv.Perm (Fin (m + 1))}
    (hπ : π.symm (Fin.last m) ≠ Fin.last m) {s : ℤ} (hs : s = -(N : ℤ) ∨ s = (N : ℤ)) :
    labelAltZMod2 b (gridLabel hn F hN ∘
      kuhnVertex ((π.symm (Fin.last m)).insertNth (α := fun _ ↦ ℤ) s b') π ∘ Fin.castSucc) = 0 := by
  set c₀ := π.symm (Fin.last m)
  set x₀ := c₀.insertNth (α := fun _ ↦ ℤ) s b'
  obtain ⟨r, hr⟩ := exists_init_kuhnVertex_eq_of_symm_last_ne x₀ hπ
  refine labelAltZMod2_eq_zero_of_apply_eq b r.castSucc_lt_succ.ne ?_
  simp only [Function.comp_apply, gridLabel]
  congr 3
  let d : Fin m := ⟨c₀.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ c₀.isLt) (Fin.val_ne_of_ne hπ)⟩
  have hd : d.castSucc = c₀ := Fin.ext rfl
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq : ∀ i : Fin (m + 1),
      (clampOne (Fin.init (scaleGrid hN (kuhnVertex x₀ π i.castSucc)) d)) ^ 2 = 1 := fun i ↦ by
    have hvc : kuhnVertex x₀ π i.castSucc c₀ = s := by
      simp [kuhnVertex, x₀, c₀, not_lt.mpr (Nat.le_of_lt_succ i.isLt)]
    have hval : Fin.init (scaleGrid hN (kuhnVertex x₀ π i.castSucc)) d = (s : ℝ) / (N : ℝ) := by
      simp [Fin.init, hd, hvc]
    rcases hs with rfl | rfl <;> simp [hval, neg_div, div_self hN0]
  have hinit_eq : Fin.init (scaleGrid hN (kuhnVertex x₀ π r.castSucc.castSucc)) =
      Fin.init (scaleGrid hN (kuhnVertex x₀ π r.succ.castSucc)) := congrArg (scaleGrid hN) hr
  exact (cubeToSphere_of_init_cubeBoundaryFactor_eq_zero
      (cubeBoundaryFactor_eq_zero_of_sq_eq_one d (hsq r.castSucc))).trans
    (by rw [hinit_eq, ← cubeToSphere_of_init_cubeBoundaryFactor_eq_zero
      (cubeBoundaryFactor_eq_zero_of_sq_eq_one d (hsq r.succ))])

/-- Inserting `s` at `Fin.last m` via `Fin.insertNth` agrees with `Fin.snoc b' s`. -/
lemma insertNth_last {m : ℕ} (s : ℤ) (b' : Fin m → ℤ) :
    (Fin.last m).insertNth (α := fun _ ↦ ℤ) s b' = Fin.snoc b' s := by
  ext c; refine Fin.lastCases ?_ (fun i ↦ ?_) c <;> simp

/-- On the top face `s = N` (`N ≥ 1`), the last facet of `(Fin.snoc b' N, permCastSucc π')` under
`gridLabel hn F hN` restricts to `gridLabel hn (F ∘ AntipodalSphere.sphereInlFun (m + 1)) hN` on the
`m`-simplex `(b', π')`. -/
lemma gridLabel_snoc_permCastSucc_top {n m : ℕ} (hn : 0 < n)
    (F : AntipodalSphere (m + 2) → AntipodalSphere n) {N : ℕ} (hN : 1 ≤ N)
    (b' : Fin m → ℤ) (π' : Equiv.Perm (Fin m)) :
    gridLabel hn F hN ∘ kuhnVertex (Fin.snoc b' (N : ℤ)) (permCastSucc π') ∘ Fin.castSucc =
      gridLabel hn (F ∘ AntipodalSphere.sphereInlFun (m + 1)) hN ∘ kuhnVertex b' π' := by
  ext i : 1
  simp [gridLabel, div_self (Nat.cast_ne_zero.mpr (by omega) : (N : ℝ) ≠ 0)]

/-- On the bottom face `s = -N` (`N ≥ 1`), antipodality of `F` identifies `labelAltZMod2 true` on
the last facet of `(Fin.snoc b' (-N), permCastSucc π')` with `labelAltZMod2 false` for
`F ∘ AntipodalSphere.sphereInlFun (m + 1)` on `(-b' - 1, π'.trans Fin.revPerm)`. -/
lemma labelAltZMod2_snoc_permCastSucc_bot {n m : ℕ} (hn : 0 < n)
    {F : AntipodalSphere (m + 2) → AntipodalSphere n}
    (hF : ∀ x, F (Multiplicative.ofAdd (1 : ZMod 2) • x) =
      Multiplicative.ofAdd (1 : ZMod 2) • F x)
    {N : ℕ} (hN : 1 ≤ N) (b' : Fin m → ℤ) (π' : Equiv.Perm (Fin m)) :
    labelAltZMod2 true (gridLabel hn F hN ∘
        kuhnVertex (Fin.snoc b' (-(N : ℤ))) (permCastSucc π') ∘ Fin.castSucc) =
      labelAltZMod2 false (gridLabel hn (F ∘ AntipodalSphere.sphereInlFun (m + 1)) hN ∘
        kuhnVertex (-b' - 1) (π'.trans Fin.revPerm)) := by
  set F' := F ∘ AntipodalSphere.sphereInlFun (m + 1)
  set τ := gridLabel hn F' hN ∘ kuhnVertex (-b' - 1) (π'.trans Fin.revPerm)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpt : (gridLabel hn F hN ∘
      kuhnVertex (Fin.snoc b' (-(N : ℤ))) (permCastSucc π') ∘ Fin.castSucc) =
        fun i ↦ (((τ ∘ Fin.revPerm) i).1, !((τ ∘ Fin.revPerm) i).2) := by
    ext i : 1
    have hneg : -scaleGrid hN (kuhnVertex b' π' i) =
        scaleGrid hN (kuhnVertex (-b' - 1) (π'.trans Fin.revPerm) (Fin.revPerm i)) := by
      rw [← scaleGrid_neg, neg_kuhnVertex_eq_rev, Fin.revPerm_apply]
    simp only [Function.comp_apply, gridLabel, kuhnVertex_snoc_permCastSucc, scaleGrid_snoc,
      Int.cast_neg, Int.cast_natCast, neg_div, div_self hN0, cubeToSphere_snoc_neg_one, hneg,
      hF, sphereLabel_gen_smul, τ, F']
    rfl
  rw [hpt, labelAltZMod2_not true (τ ∘ Fin.revPerm), Bool.not_true,
    labelAltZMod2_comp_perm false τ Fin.revPerm]

/-- The antipodal grid-and-permutation involution `(b', π') ↦ (-b' - 1, π'.trans Fin.revPerm)`
preserves double sums over `cubeGrid m N × Equiv.Perm (Fin m)`. -/
lemma sum_cubeGrid_perm_antipodal {m : ℕ} (N : ℤ)
    (G : (Fin m → ℤ) → Equiv.Perm (Fin m) → ZMod 2) :
    (∑ b' ∈ cubeGrid m N, ∑ π' : Equiv.Perm (Fin m), G (-b' - 1) (π'.trans Fin.revPerm)) =
      ∑ b' ∈ cubeGrid m N, ∑ π' : Equiv.Perm (Fin m), G b' π' := by
  have hmem : ∀ b' ∈ cubeGrid m N, -b' - 1 ∈ cubeGrid m N := fun b' hb' ↦ by
    rw [mem_cubeGrid] at hb' ⊢
    intro c; have := hb' c
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.one_apply]; omega
  have hinv : ∀ b' : Fin m → ℤ, -(-b' - 1) - 1 = b' := fun b' ↦ by
    ext c; simp only [Pi.sub_apply, Pi.neg_apply, Pi.one_apply]; omega
  refine Finset.sum_bij' (fun b' _ ↦ -b' - 1) (fun b' _ ↦ -b' - 1) hmem hmem
    (fun b' _ ↦ hinv b') (fun b' _ ↦ hinv b') fun b' _ ↦ ?_
  exact Fintype.sum_equiv
    { toFun := fun π' ↦ π'.trans Fin.revPerm
      invFun := fun π' ↦ π'.trans Fin.revPerm
      left_inv := fun π' ↦ by ext; simp
      right_inv := fun π' ↦ by ext; simp } _ _ (fun _ ↦ rfl)

end AntipodalSphere

end KuhnCubicalSubdivision

section KuhnParityAndBorsukUlam

namespace AntipodalSphere

/-- `kuhnParitySum hn F hN` is the total `ZMod 2` parity sum of
`labelAltZMod2 true + labelAltZMod2 false` over all Kuhn `k`-simplices `(b, π)` in
`cubeGrid k N × Equiv.Perm (Fin k)`. -/
noncomputable def kuhnParitySum {n k : ℕ} (hn : 0 < n)
    (F : AntipodalSphere (k + 1) → AntipodalSphere n) {N : ℕ} (hN : 1 ≤ N) : ZMod 2 :=
  ∑ b ∈ cubeGrid k N, ∑ π : Equiv.Perm (Fin k),
    (labelAltZMod2 true (gridLabel hn F hN ∘ kuhnVertex b π) +
     labelAltZMod2 false (gridLabel hn F hN ∘ kuhnVertex b π))

lemma kuhnParitySum_def {n k : ℕ} (hn : 0 < n)
    (F : AntipodalSphere (k + 1) → AntipodalSphere n) {N : ℕ} (hN : 1 ≤ N) :
    kuhnParitySum hn F hN =
      ∑ b ∈ cubeGrid k N, ∑ π : Equiv.Perm (Fin k),
        (labelAltZMod2 true (gridLabel hn F hN ∘ kuhnVertex b π) +
         labelAltZMod2 false (gridLabel hn F hN ∘ kuhnVertex b π)) := rfl

/-- In dimension `k = 0` (`1 ≤ N`), `AntipodalSphere.kuhnParitySum` evaluates on the unique
`0`-simplex to `1 : ZMod 2`. -/
@[simp, grind =]
lemma kuhnParitySum_zero {n : ℕ} (hn : 0 < n)
    (F : AntipodalSphere 1 → AntipodalSphere n) {N : ℕ} (hN : 1 ≤ N) :
    kuhnParitySum hn F hN = 1 := by
  have hmono : ∀ τ : Fin (0 + 1) → Fin n × Bool, Monotone (fun i ↦ (τ i).1) :=
    fun _ i j _ ↦ by rw [Fin.eq_zero i, Fin.eq_zero j]
  have hinj : ∀ τ : Fin (0 + 1) → Fin n × Bool, Function.Injective (fun i ↦ (τ i).1) :=
    fun _ i j _ ↦ by rw [Fin.eq_zero i, Fin.eq_zero j]
  rw [kuhnParitySum, cubeGrid_zero, Fintype.sum_unique, Fintype.sum_unique,
    labelAltZMod2_of_monotone true (hmono _), labelAltZMod2_of_monotone false (hmono _)]
  simp only [hinj _, ↓reduceIte]
  simpa [Fin.sum_univ_one] using boolAltZMod2_add_not true
    (fun i ↦ (gridLabel hn F hN (kuhnVertex default default i)).2)

/-- By the Pigeonhole Principle, when `k = n` (`F : AntipodalSphere (n + 1) → AntipodalSphere n`),
every Kuhn `n`-simplex has `n + 1` vertices labeled in `Fin n × Bool`, so
`kuhnParitySum hn F hN = 0`. -/
lemma kuhnParitySum_self_eq_zero {n : ℕ} (hn : 0 < n)
    (F : AntipodalSphere (n + 1) → AntipodalSphere n) {N : ℕ} (hN : 1 ≤ N) :
    kuhnParitySum hn F hN = 0 := by
  simp [kuhnParitySum]

/-- Summing `labelAltZMod2 true` over all permutations `π : Equiv.Perm (Fin (m + 1))` and all
`m + 2` facets of the Kuhn simplex `(b, π)` (`1 ≤ N`) cancels interior facets and leaves the
difference of last facets across the unit step in coordinate `π.symm (Fin.last m)`. -/
lemma sum_perm_kuhnFacet_eq {n m : ℕ} (hn : 0 < n)
    (F : AntipodalSphere (m + 2) → AntipodalSphere n) {N : ℕ} (hN : 1 ≤ N)
    (b : Fin (m + 1) → ℤ) :
    (∑ π : Equiv.Perm (Fin (m + 1)), ∑ j : Fin (m + 2),
        labelAltZMod2 true (gridLabel hn F hN ∘ kuhnVertex b π ∘ j.succAbove)) =
      ∑ π : Equiv.Perm (Fin (m + 1)),
        (labelAltZMod2 true (gridLabel hn F hN ∘ kuhnVertex b π ∘ Fin.castSucc) +
         labelAltZMod2 true (gridLabel hn F hN ∘
           kuhnVertex (b + Pi.single (π.symm (Fin.last m)) 1) π ∘ Fin.castSucc)) := by
  have hsplit : ∀ π : Equiv.Perm (Fin (m + 1)),
      (∑ j : Fin (m + 2), labelAltZMod2 true (gridLabel hn F hN ∘ kuhnVertex b π ∘ j.succAbove)) =
        labelAltZMod2 true (gridLabel hn F hN ∘ kuhnVertex b π ∘ Fin.succ) +
        ((∑ r : Fin m, labelAltZMod2 true
            (gridLabel hn F hN ∘ kuhnVertex b π ∘ r.castSucc.succ.succAbove)) +
         labelAltZMod2 true (gridLabel hn F hN ∘ kuhnVertex b π ∘ Fin.castSucc)) := fun π ↦ by
    rw [Fin.sum_univ_succ, Fin.succAbove_zero, Fin.sum_univ_castSucc, Fin.succ_last,
      Fin.succAbove_last]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have hint : (∑ x : Fin m, ∑ y : Equiv.Perm (Fin (m + 1)),
      labelAltZMod2 true (gridLabel hn F hN ∘ kuhnVertex b y ∘ x.castSucc.succ.succAbove)) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ sum_perm_zmod2_eq_zero_of_swap r _ fun π ↦ by
      rw [kuhnVertex_swap_succAbove]
  rw [hint, zero_add, add_comm]
  congr 1
  let erot : Equiv.Perm (Fin (m + 1)) ≃ Equiv.Perm (Fin (m + 1)) :=
    { toFun := fun π ↦ π.trans (finRotate (m + 1))
      invFun := fun π ↦ π.trans (finRotate (m + 1)).symm
      left_inv := fun π ↦ by ext; simp
      right_inv := fun π ↦ by ext; simp }
  rw [← Fintype.sum_equiv erot _ _ (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  dsimp [erot]; rw [kuhnVertex_finRotate_succ]

/-- For an antipodal map `F` without complementary labels on the Kuhn `(m + 1)`-simplices of
`cubeGrid (m + 1) N`, `AntipodalSphere.kuhnParitySum` in dimension `m + 1` equals
`AntipodalSphere.kuhnParitySum` in dimension `m` for the equatorial restriction
`F ∘ AntipodalSphere.sphereInlFun (m + 1)`. -/
lemma kuhnParitySum_succ {n m : ℕ} (hn : 0 < n)
    {F : AntipodalSphere (m + 2) → AntipodalSphere n}
    (hF : ∀ x, F (Multiplicative.ofAdd (1 : ZMod 2) • x) =
      Multiplicative.ofAdd (1 : ZMod 2) • F x)
    {N : ℕ} (hN : 1 ≤ N)
    (hcomp : ∀ b ∈ cubeGrid (m + 1) N, ∀ π : Equiv.Perm (Fin (m + 1)), ∀ i₁ i₂ : Fin (m + 2),
      (gridLabel hn F hN (kuhnVertex b π i₁)).1 = (gridLabel hn F hN (kuhnVertex b π i₂)).1 →
        (gridLabel hn F hN (kuhnVertex b π i₁)).2 = (gridLabel hn F hN (kuhnVertex b π i₂)).2) :
    kuhnParitySum hn F hN =
      kuhnParitySum hn (F ∘ AntipodalSphere.sphereInlFun (m + 1)) hN := by
  let L : (Fin (m + 1) → ℤ) → Equiv.Perm (Fin (m + 1)) → ZMod 2 :=
    fun b π ↦ labelAltZMod2 true (gridLabel hn F hN ∘ kuhnVertex b π ∘ Fin.castSucc)
  have h1 : kuhnParitySum hn F hN =
      ∑ π : Equiv.Perm (Fin (m + 1)), ∑ b ∈ cubeGrid (m + 1) N,
        (L b π + L (b + Pi.single (π.symm (Fin.last m)) 1) π) := by
    rw [kuhnParitySum]
    refine (Finset.sum_congr rfl fun b hb ↦ ?_).trans Finset.sum_comm
    have hrow : ∀ π : Equiv.Perm (Fin (m + 1)),
        labelAltZMod2 true (gridLabel hn F hN ∘ kuhnVertex b π) +
          labelAltZMod2 false (gridLabel hn F hN ∘ kuhnVertex b π) =
        ∑ j : Fin (m + 2),
          labelAltZMod2 true (gridLabel hn F hN ∘ kuhnVertex b π ∘ j.succAbove) :=
      fun π ↦ labelAltZMod2_add_not true (hcomp b hb π)
    simp_rw [hrow]
    exact sum_perm_kuhnFacet_eq hn F hN b
  have h2 : ∀ π : Equiv.Perm (Fin (m + 1)),
      (∑ b ∈ cubeGrid (m + 1) N, (L b π + L (b + Pi.single (π.symm (Fin.last m)) 1) π)) =
        ∑ b' ∈ cubeGrid m N,
          (L ((π.symm (Fin.last m)).insertNth (α := fun _ ↦ ℤ) (-(N : ℤ)) b') π +
           L ((π.symm (Fin.last m)).insertNth (α := fun _ ↦ ℤ) (N : ℤ) b') π) := fun π ↦ by
    rw [sum_cubeGrid_insertNth (N : ℤ) (π.symm (Fin.last m))]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    simp_rw [insertNth_add_single]
    exact sum_Ico_zmod2_add_succ
      (fun t ↦ L ((π.symm (Fin.last m)).insertNth (α := fun _ ↦ ℤ) t b') π) (by omega)
  rw [h1, Finset.sum_congr rfl fun π _ ↦ h2 π]
  rw [sum_perm_zmod2_eq_sum_permCastSucc _ fun π hπ ↦ Finset.sum_eq_zero fun b' _ ↦ by
    dsimp only [L]
    rw [labelAltZMod2_insertNth_castSucc_eq_zero hn F hN true b' hπ (Or.inl rfl),
      labelAltZMod2_insertNth_castSucc_eq_zero hn F hN true b' hπ (Or.inr rfl), add_zero]]
  dsimp only [L]
  simp_rw [permCastSucc_symm_last, insertNth_last]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_add_distrib, labelAltZMod2_snoc_permCastSucc_bot hn hF hN,
    gridLabel_snoc_permCastSucc_top hn F hN]
  rw [sum_cubeGrid_perm_antipodal (N : ℤ) (fun x x_1 ↦ labelAltZMod2 false
      (gridLabel hn (F ∘ AntipodalSphere.sphereInlFun (m + 1)) hN ∘ kuhnVertex x x_1)),
    add_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b' _ ↦ Finset.sum_add_distrib.symm

/-- For every dimension `k : ℕ`, mesh `N ≥ 1`, and antipodal map
`F : AntipodalSphere (k + 1) → AntipodalSphere n` without complementary labels on adjacent integer
grid points of `{-N, ..., N}^k`, the Kuhn parity sum `kuhnParitySum hn F hN` equals `1 : ZMod 2`. -/
lemma kuhnParitySum_eq_one {n : ℕ} (hn : 0 < n) {N : ℕ} (hN : 1 ≤ N) :
    ∀ (k : ℕ) (F : AntipodalSphere (k + 1) → AntipodalSphere n),
      (∀ x, F (Multiplicative.ofAdd (1 : ZMod 2) • x) =
        Multiplicative.ofAdd (1 : ZMod 2) • F x) →
      (∀ x₁ x₂ : Fin k → ℤ,
        (∀ c, -(N : ℤ) ≤ x₁ c ∧ x₁ c ≤ N) → (∀ c, -(N : ℤ) ≤ x₂ c ∧ x₂ c ≤ N) →
        (∀ c, |x₁ c - x₂ c| ≤ 1) →
        (gridLabel hn F hN x₁).1 = (gridLabel hn F hN x₂).1 →
          (gridLabel hn F hN x₁).2 = (gridLabel hn F hN x₂).2) →
      kuhnParitySum hn F hN = 1
  | 0, F, _, _ => kuhnParitySum_zero hn F hN
  | m + 1, F, hF, hcomp => by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcomp_kuhn : ∀ b ∈ cubeGrid (m + 1) N, ∀ π : Equiv.Perm (Fin (m + 1)),
        ∀ i₁ i₂ : Fin (m + 2),
          (gridLabel hn F hN (kuhnVertex b π i₁)).1 = (gridLabel hn F hN (kuhnVertex b π i₂)).1 →
            (gridLabel hn F hN (kuhnVertex b π i₁)).2 =
              (gridLabel hn F hN (kuhnVertex b π i₂)).2 := fun b hb π i₁ i₂ ↦ by
      have hmem : ∀ i : Fin (m + 2), ∀ c : Fin (m + 1),
          -(N : ℤ) ≤ kuhnVertex b π i c ∧ kuhnVertex b π i c ≤ N := fun i c ↦ by
        have hc := (mem_cubeGrid.mp hb) c
        simp only [kuhnVertex]; split_ifs <;> omega
      exact hcomp _ _ (hmem i₁) (hmem i₂) (abs_kuhnVertex_sub_le_one b π i₁ i₂)
    rw [kuhnParitySum_succ hn hF hN hcomp_kuhn]
    refine kuhnParitySum_eq_one hn hN m (F ∘ AntipodalSphere.sphereInlFun (m + 1)) ?_ ?_
    · intro x
      simp only [Function.comp_apply, ← hF,
        AntipodalSphere.sphereInlFun_smul (Multiplicative.ofAdd (1 : ZMod 2)) x]
    · intro x₁ x₂ hx₁ hx₂ hdiff
      have hgl : ∀ x : Fin m → ℤ,
          gridLabel hn (F ∘ AntipodalSphere.sphereInlFun (m + 1)) hN x =
            gridLabel hn F hN (Fin.snoc x (N : ℤ)) := fun x ↦ by
        simp [gridLabel, div_self hN0]
      rw [hgl x₁, hgl x₂]
      refine hcomp (Fin.snoc x₁ (N : ℤ)) (Fin.snoc x₂ (N : ℤ))
        (fun c ↦ Fin.lastCases (by simp) (fun i ↦ by simp [hx₁]) c)
        (fun c ↦ Fin.lastCases (by simp) (fun i ↦ by simp [hx₂]) c)
        (fun c ↦ Fin.lastCases (by simp) (fun i ↦ by simp [hdiff]) c)

/-- For any positive dimension `n` and continuous map
`F : AntipodalSphere (n + 1) → AntipodalSphere n`, uniform continuity on the compact cube
`[-1, 1]^n` yields a mesh `N ≥ 1` such that adjacent integer grid points in `{-N, ..., N}^n` never
receive complementary labels under `gridLabel hn F hN`. -/
lemma exists_grid_no_complementary_labels {n : ℕ} (hn : 0 < n)
    {F : AntipodalSphere (n + 1) → AntipodalSphere n} (hF_cont : Continuous F) :
    ∃ (N : ℕ) (hN : 1 ≤ N),
      ∀ x₁ x₂ : Fin n → ℤ,
        (∀ c, -(N : ℤ) ≤ x₁ c ∧ x₁ c ≤ N) → (∀ c, -(N : ℤ) ≤ x₂ c ∧ x₂ c ≤ N) →
        (∀ c, |x₁ c - x₂ c| ≤ 1) →
        (gridLabel hn F hN x₁).1 = (gridLabel hn F hN x₂).1 →
          (gridLabel hn F hN x₁).2 = (gridLabel hn F hN x₂).2 := by
  let K : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1)
  have hK : IsCompact K := isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  have hΦ : Continuous (fun u : Fin n → ℝ ↦ (F (cubeToSphere n u)).val) :=
    continuous_subtypeVal.comp (hF_cont.comp (continuous_cubeToSphere n))
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hΦ.continuousOn) (1 / (n : ℝ))
    (div_pos one_pos (Nat.cast_pos.mpr hn))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  let N := max N₀ 1
  have hN : 1 ≤ N := le_max_right N₀ 1
  refine ⟨N, hN, ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1N_lt : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_pos]
    have hlt := (div_lt_iff₀ hδ).mp (hN₀.trans_le (Nat.cast_le.mpr (le_max_left N₀ 1)))
    linarith
  intro x₁ x₂ hx₁ hx₂ hdiff
  have hmemK : ∀ x : Fin n → ℤ, (∀ c, -(N : ℤ) ≤ x c ∧ x c ≤ N) → scaleGrid hN x ∈ K :=
    fun x hx c _ ↦
      ⟨(le_div_iff₀ hN_pos).mpr (by linarith [(by exact_mod_cast (hx c).1 : -(N : ℝ) ≤ x c)]),
       (div_le_iff₀ hN_pos).mpr (by linarith [(by exact_mod_cast (hx c).2 : (x c : ℝ) ≤ N)])⟩
  have hd : dist (scaleGrid hN x₁) (scaleGrid hN x₂) < δ := by
    rw [dist_pi_lt_iff hδ]
    intro c
    calc dist (scaleGrid hN x₁ c) (scaleGrid hN x₂ c)
        = |(x₁ c : ℝ) - (x₂ c : ℝ)| / (N : ℝ) := by
          simp [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hN_pos]
      _ ≤ 1 / (N : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hdiff c) hN_pos.le
      _ < δ := h1N_lt
  have hnorm : ‖(F (cubeToSphere n (scaleGrid hN x₁))).val -
      (F (cubeToSphere n (scaleGrid hN x₂))).val‖ < 1 / (n : ℝ) := by
    simpa [dist_eq_norm] using hdist _ (hmemK x₁ hx₁) _ (hmemK x₂ hx₂) hd
  exact sphereLabelSign_eq_of_norm_sub_lt hn hnorm

end AntipodalSphere

/-- For every dimension $m \in \mathbb{N}$, there does not exist a continuous
$\mathbb{Z}/2\mathbb{Z}$-equivariant map `AntipodalSphere (m + 1) → AntipodalSphere m`. -/
theorem no_antipodal_map_sphere_succ (m : ℕ)
    (f : AntipodalSphere (m + 1) → AntipodalSphere m) (hf_cont : Continuous f)
    (hf_anti : ∀ g : Multiplicative (ZMod 2), ∀ x : AntipodalSphere (m + 1),
      f (g • x) = g • f x) :
    False := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact no_antipodal_map_sphere_one_to_zero f
  · obtain ⟨N, hN, hcomp⟩ := AntipodalSphere.exists_grid_no_complementary_labels hm hf_cont
    have h1 := AntipodalSphere.kuhnParitySum_eq_one hm hN m f
      (hf_anti (Multiplicative.ofAdd 1)) hcomp
    exact one_ne_zero (h1.symm.trans (AntipodalSphere.kuhnParitySum_self_eq_zero hm f hN))

namespace AntipodalSphere

/-- For every dimension $m \in \mathbb{N}$, the Borsuk–Ulam non-existence property
`AntipodalSphere.BorsukUlamFor m` holds unconditionally. -/
theorem borsukUlamFor (m : ℕ) : AntipodalSphere.BorsukUlamFor m :=
  ⟨fun f ↦ no_antipodal_map_sphere_succ m f f.continuous f.map_smul⟩

end AntipodalSphere

export AntipodalSphere (borsukUlamFor)

end KuhnParityAndBorsukUlam
