module

public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.Analysis.Convex.StdSimplex

/-!
# Cumulative Simplex Grids and Kuhn Simplices

Cumulative integer simplex grids $V_{d, N}$, extended cumulative coordinates, integer barycentric
weights $w_N(z)$, scaled geometric simplex embeddings $\iota_{d, N} : V_{d, N} \to \Delta^d$, Kuhn
$d$-simplices $(b, \pi)$ with coordinate-sum injectivity and vertex-set recovery, grid membership
at resolution $N$, and the $1 / N$ coordinate mesh bound.

## Main declarations

- `IsCumulativeGridPoint`, `CumulativeGridPoint`, `cumulativeGridFinset`, `kuhnExtendedCoord`,
  `kuhnBarycentricWeight`, `kuhnToSimplex`, `kuhnToStdSimplex`: cumulative grid points $V_{d, N}$,
  integer barycentric weights $w_N(z)$, and scaled geometric embeddings into $\Delta^d$.
- `isCumulativeGridPoint_iff_monotone_kuhnExtendedCoord`,
  `isCumulativeGridPoint_iff_forall_kuhnBarycentricWeight_nonneg`, `sum_kuhnBarycentricWeight`,
  `kuhnToSimplex_mem_range_weights`: weight characterizations, telescoping sum, and simplex image.
- `kuhnVertex`, `sum_kuhnVertex`, `strictMono_sum_kuhnVertex`, `kuhnVertex_injective`,
  `kuhnVertex_range_eq_iff`, `abs_kuhnBarycentricWeight_kuhnVertex_sub_le_one`: Kuhn $d$-simplex
  vertices, strict monotonicity of coordinate sums, vertex-set recovery, and integer weight mesh
  bounds.
- `IsGridKuhnSimplex`, `gridKuhnVertex`, `gridKuhnSimplexFinset`, `card_gridKuhnSimplexFinset`,
  `gridKuhnSimplexFinset_eq_iff`, `abs_kuhnToSimplex_gridKuhnVertex_sub_le`: grid membership at
  resolution $N$, $(d + 1)$-element vertex sets, and the $1 / N$ mesh bound on $\Delta^d$.
-/

@[expose] public section

section CumulativeGrid

/-- A cumulative grid point of resolution $N$ in dimension $d$ is a monotone tuple
$z : \mathrm{Fin}(d) \to \mathbb{Z}$ with $0 \le z(r) \le N$ for all $r \in \mathrm{Fin}(d)$. -/
def IsCumulativeGridPoint (d N : ℕ) (z : Fin d → ℤ) : Prop :=
  Monotone z ∧ ∀ r : Fin d, 0 ≤ z r ∧ z r ≤ (N : ℤ)

/-- Definitional characterization of `IsCumulativeGridPoint d N z`. -/
theorem isCumulativeGridPoint_def (d N : ℕ) (z : Fin d → ℤ) :
    IsCumulativeGridPoint d N z ↔ Monotone z ∧ ∀ r : Fin d, 0 ≤ z r ∧ z r ≤ (N : ℤ) := by rfl

/-- Characterization of `IsCumulativeGridPoint d N z`: `z` is monotone and takes values in
`[0, N]`. -/
@[simp, grind =] theorem isCumulativeGridPoint_iff {d N : ℕ} {z : Fin d → ℤ} :
    IsCumulativeGridPoint d N z ↔ Monotone z ∧ ∀ r : Fin d, 0 ≤ z r ∧ z r ≤ (N : ℤ) := by rfl

/-- In dimension $0$, every tuple `z : Fin 0 → ℤ` is a cumulative grid point. -/
theorem isCumulativeGridPoint_zero_dim (N : ℕ) (z : Fin 0 → ℤ) : IsCumulativeGridPoint 0 N z :=
  ⟨fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩

/-- The constant zero tuple is a cumulative grid point for every $d$ and $N$. -/
theorem isCumulativeGridPoint_zero (d N : ℕ) : IsCumulativeGridPoint d N 0 :=
  ⟨monotone_const, fun _ ↦ ⟨le_rfl, Nat.cast_nonneg N⟩⟩

/-- The constant $N$ tuple is a cumulative grid point for every $d$ and $N$. -/
theorem isCumulativeGridPoint_const_natCast (d N : ℕ) :
    IsCumulativeGridPoint d N (fun _ ↦ (N : ℤ)) :=
  ⟨monotone_const, fun _ ↦ ⟨Nat.cast_nonneg N, le_rfl⟩⟩

/-- Decidability of `IsCumulativeGridPoint d N`. -/
instance instDecidablePredIsCumulativeGridPoint (d N : ℕ) :
    DecidablePred (IsCumulativeGridPoint d N) := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- The finite carrier $V_{d, N}$ of cumulative grid points of resolution $N$ in dimension $d$. -/
abbrev CumulativeGridPoint (d N : ℕ) : Type :=
  {z : Fin d → ℤ // IsCumulativeGridPoint d N z}

/-- Finite enumeration of cumulative grid tuples in `[0, N]^d`. -/
def cumulativeGridFinset (d N : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (0 : ℤ) (N : ℤ)).filter Monotone

/-- Definitional equation for `cumulativeGridFinset`. -/
theorem cumulativeGridFinset_def (d N : ℕ) : cumulativeGridFinset d N =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (0 : ℤ) (N : ℤ)).filter Monotone := by rfl

/-- Membership in `cumulativeGridFinset d N` is equivalent to `IsCumulativeGridPoint d N z`. -/
@[simp, grind =] theorem mem_cumulativeGridFinset_iff {d N : ℕ} {z : Fin d → ℤ} :
    z ∈ cumulativeGridFinset d N ↔ IsCumulativeGridPoint d N z := by
  simp only [cumulativeGridFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    isCumulativeGridPoint_iff, and_comm]

/-- Finite type structure on `CumulativeGridPoint d N`. -/
instance instFintypeCumulativeGridPoint (d N : ℕ) : Fintype (CumulativeGridPoint d N) where
  elems := (cumulativeGridFinset d N).subtype (IsCumulativeGridPoint d N)
  complete z := Finset.mem_subtype.mpr (mem_cumulativeGridFinset_iff.mpr z.property)

/-- Pointedness of `CumulativeGridPoint d N` via the all-zero tuple. -/
instance instInhabitedCumulativeGridPoint (d N : ℕ) : Inhabited (CumulativeGridPoint d N) :=
  ⟨⟨0, isCumulativeGridPoint_zero d N⟩⟩

/-- In dimension $0$, `CumulativeGridPoint 0 N` has a unique element. -/
instance instUniqueCumulativeGridPointZero (N : ℕ) : Unique (CumulativeGridPoint 0 N) where
  default := ⟨0, isCumulativeGridPoint_zero 0 N⟩
  uniq _ := Subtype.ext (funext fun r ↦ Fin.elim0 r)

/-- For positive dimension and positive resolution, `CumulativeGridPoint (d + 1) (N + 1)` is
nontrivial (witnessed by the all-$0$ and all-$(N + 1)$ grid points). -/
instance instNontrivialCumulativeGridPointSucc (d N : ℕ) :
    Nontrivial (CumulativeGridPoint (d + 1) (N + 1)) :=
  ⟨⟨0, isCumulativeGridPoint_zero (d + 1) (N + 1)⟩,
   ⟨fun _ ↦ ((N + 1 : ℕ) : ℤ), isCumulativeGridPoint_const_natCast (d + 1) (N + 1)⟩,
   fun h ↦ by
     have h0 := congrFun (congrArg Subtype.val h) 0
     simp only [Pi.zero_apply, Nat.cast_add, Nat.cast_one] at h0; omega⟩

/-- Positive non-vacuity witness for `IsCumulativeGridPoint` in positive dimension. -/
theorem exists_isCumulativeGridPoint (d N : ℕ) :
    ∃ z : Fin (d + 1) → ℤ, IsCumulativeGridPoint (d + 1) N z :=
  ⟨0, isCumulativeGridPoint_zero (d + 1) N⟩

/-- Negative non-tautology witness for `IsCumulativeGridPoint` in positive dimension. -/
theorem exists_not_isCumulativeGridPoint (d N : ℕ) :
    ∃ z : Fin (d + 1) → ℤ, ¬ IsCumulativeGridPoint (d + 1) N z :=
  ⟨fun _ ↦ -1, fun h ↦ by have h0 := (h.2 0).1; dsimp only at h0; omega⟩

/-- Extended cumulative coordinates `(0, z(0), ..., z(d - 1), N)` indexed by `Fin (d + 2)`. -/
def kuhnExtendedCoord (d N : ℕ) (z : Fin d → ℤ) : Fin (d + 2) → ℤ :=
  Fin.cons 0 (Fin.snoc (α := fun _ ↦ ℤ) z (N : ℤ))

/-- Definitional equation for `kuhnExtendedCoord`. -/
theorem kuhnExtendedCoord_def (d N : ℕ) (z : Fin d → ℤ) :
    kuhnExtendedCoord d N z = Fin.cons 0 (Fin.snoc (α := fun _ ↦ ℤ) z (N : ℤ)) := by rfl

/-- The initial extended coordinate `kuhnExtendedCoord d N z 0` equals `0`. -/
@[simp, grind =] theorem kuhnExtendedCoord_zero (d N : ℕ) (z : Fin d → ℤ) :
    kuhnExtendedCoord d N z 0 = 0 := Fin.cons_zero 0 _

/-- Each interior extended coordinate `kuhnExtendedCoord d N z r.castSucc.succ` equals `z r`. -/
@[simp, grind =] theorem kuhnExtendedCoord_succ_castSucc (d N : ℕ) (z : Fin d → ℤ) (r : Fin d) :
    kuhnExtendedCoord d N z r.castSucc.succ = z r := by
  rw [kuhnExtendedCoord, Fin.cons_succ, Fin.snoc_castSucc]

/-- The final extended coordinate `kuhnExtendedCoord d N z (Fin.last (d + 1))` equals `N`. -/
@[simp, grind =] theorem kuhnExtendedCoord_last (d N : ℕ) (z : Fin d → ℤ) :
    kuhnExtendedCoord d N z (Fin.last (d + 1)) = (N : ℤ) := by
  rw [← Fin.succ_last, kuhnExtendedCoord, Fin.cons_succ, Fin.snoc_last]

/-- Integer barycentric weights $w_N(z) : \mathrm{Fin}(d + 1) \to \mathbb{Z}$ of
$z : \mathrm{Fin}(d) \to \mathbb{Z}$ at resolution $N$, given by consecutive differences of
`kuhnExtendedCoord d N z`. -/
def kuhnBarycentricWeight (d N : ℕ) (z : Fin d → ℤ) (i : Fin (d + 1)) : ℤ :=
  kuhnExtendedCoord d N z i.succ - kuhnExtendedCoord d N z i.castSucc

/-- Definitional equation for `kuhnBarycentricWeight`. -/
theorem kuhnBarycentricWeight_def (d N : ℕ) (z : Fin d → ℤ) (i : Fin (d + 1)) :
    kuhnBarycentricWeight d N z i =
      kuhnExtendedCoord d N z i.succ - kuhnExtendedCoord d N z i.castSucc := by rfl

/-- In dimension $0$, the unique integer barycentric weight equals $N$. -/
@[simp, grind =] theorem kuhnBarycentricWeight_zero_dim (N : ℕ) (z : Fin 0 → ℤ) (i : Fin 1) :
    kuhnBarycentricWeight 0 N z i = (N : ℤ) := by
  fin_cases i
  change kuhnExtendedCoord 0 N z (Fin.last 1) - kuhnExtendedCoord 0 N z 0 = (N : ℤ)
  rw [kuhnExtendedCoord_last, kuhnExtendedCoord_zero, sub_zero]

/-- In dimension $d + 1$, the $0$-th integer barycentric weight is $z(0)$. -/
@[simp, grind =] theorem kuhnBarycentricWeight_succ_zero (d N : ℕ) (z : Fin (d + 1) → ℤ) :
    kuhnBarycentricWeight (d + 1) N z 0 = z 0 := by
  have h1 : (0 : Fin (d + 2)).succ = (0 : Fin (d + 1)).castSucc.succ := rfl
  rw [kuhnBarycentricWeight, Fin.castSucc_zero, kuhnExtendedCoord_zero, sub_zero, h1,
    kuhnExtendedCoord_succ_castSucc]

/-- In dimension $d + 1$, the interior integer barycentric weight at `j.castSucc.succ` is
`z j.succ - z j.castSucc`. -/
@[simp, grind =]
theorem kuhnBarycentricWeight_succ_succ_castSucc (d N : ℕ) (z : Fin (d + 1) → ℤ) (j : Fin d) :
    kuhnBarycentricWeight (d + 1) N z j.castSucc.succ = z j.succ - z j.castSucc := by
  have h1 : j.castSucc.succ.succ = j.succ.castSucc.succ := by ext; simp
  have h2 : j.castSucc.succ.castSucc = j.castSucc.castSucc.succ := by ext; simp
  rw [kuhnBarycentricWeight, h1, h2, kuhnExtendedCoord_succ_castSucc,
    kuhnExtendedCoord_succ_castSucc]

/-- In dimension $d + 1$, the top integer barycentric weight at `Fin.last (d + 1)` is
`N - z (Fin.last d)`. -/
@[simp, grind =] theorem kuhnBarycentricWeight_succ_last (d N : ℕ) (z : Fin (d + 1) → ℤ) :
    kuhnBarycentricWeight (d + 1) N z (Fin.last (d + 1)) = (N : ℤ) - z (Fin.last d) := by
  have h1 : (Fin.last (d + 1)).succ = Fin.last (d + 2) := Fin.succ_last (d + 1)
  have h2 : (Fin.last (d + 1)).castSucc = (Fin.last d).castSucc.succ := by ext; simp
  rw [kuhnBarycentricWeight, h1, h2, kuhnExtendedCoord_last, kuhnExtendedCoord_succ_castSucc]

private lemma fin_sum_succ_sub_castSucc {G : Type*} [AddCommGroup G] :
    ∀ {n : ℕ} (f : Fin (n + 1) → G),
      (∑ i : Fin n, (f i.succ - f i.castSucc)) = f (Fin.last n) - f 0
  | 0, _ => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_sum_succ_sub_castSucc (fun i : Fin (n + 1) ↦ f i.castSucc)
    have hcongr : (∑ i : Fin n, (f i.castSucc.succ - f i.castSucc.castSucc)) =
        ∑ i : Fin n, (f i.succ.castSucc - f i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.castSucc_succ]
    rw [hcongr, ih, Fin.castSucc_zero, Fin.succ_last]; abel

/-- Telescoping sum identity $\sum_{i = 0}^{d} w_N(z)(i) = N$ for every tuple
$z : \mathrm{Fin}(d) \to \mathbb{Z}$. -/
@[simp] theorem sum_kuhnBarycentricWeight (d N : ℕ) (z : Fin d → ℤ) :
    ∑ i : Fin (d + 1), kuhnBarycentricWeight d N z i = (N : ℤ) := by
  simp_rw [kuhnBarycentricWeight_def]
  rw [fin_sum_succ_sub_castSucc, kuhnExtendedCoord_last, kuhnExtendedCoord_zero, sub_zero]

/-- A tuple $z : \mathrm{Fin}(d) \to \mathbb{Z}$ is a cumulative grid point of resolution $N$ if and
only if its extended coordinate tuple `(0, z(0), ..., z(d - 1), N)` is monotone. -/
theorem isCumulativeGridPoint_iff_monotone_kuhnExtendedCoord {d N : ℕ} {z : Fin d → ℤ} :
    IsCumulativeGridPoint d N z ↔ Monotone (kuhnExtendedCoord d N z) := by
  constructor
  · rintro ⟨hmono, hbds⟩ a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact le_rfl
      | succ b' =>
        cases b' using Fin.lastCases with
        | last => rw [kuhnExtendedCoord_zero, Fin.succ_last, kuhnExtendedCoord_last]; omega
        | cast b'' =>
          rw [kuhnExtendedCoord_zero, kuhnExtendedCoord_succ_castSucc]; exact (hbds b'').1
    | succ a' =>
      cases b using Fin.cases with
      | zero => exact absurd hab (not_le_of_gt (Fin.succ_pos a'))
      | succ b' =>
        have hab' : a' ≤ b' := Fin.succ_le_succ_iff.mp hab
        cases a' using Fin.lastCases with
        | last => rw [← le_antisymm (Fin.le_last b') hab']
        | cast a'' =>
          cases b' using Fin.lastCases with
          | last =>
            rw [kuhnExtendedCoord_succ_castSucc, Fin.succ_last, kuhnExtendedCoord_last]
            exact (hbds a'').2
          | cast b'' =>
            rw [kuhnExtendedCoord_succ_castSucc, kuhnExtendedCoord_succ_castSucc]
            exact hmono (Fin.castSucc_le_castSucc_iff.mp hab')
  · intro hmono
    refine ⟨fun r s hrs ↦ ?_, fun r ↦ ⟨?_, ?_⟩⟩
    · simpa [kuhnExtendedCoord_succ_castSucc] using
        hmono (Fin.succ_le_succ_iff.mpr (Fin.castSucc_le_castSucc_iff.mpr hrs))
    · simpa [kuhnExtendedCoord_zero, kuhnExtendedCoord_succ_castSucc] using
        hmono (Fin.zero_le r.castSucc.succ)
    · have h := hmono (Fin.succ_le_succ_iff.mpr (Fin.le_last r.castSucc))
      rwa [kuhnExtendedCoord_succ_castSucc, Fin.succ_last, kuhnExtendedCoord_last] at h

/-- A tuple $z : \mathrm{Fin}(d) \to \mathbb{Z}$ is a cumulative grid point of resolution $N$ if and
only if all its integer barycentric weights $w_N(z)(i)$ are nonnegative. -/
theorem isCumulativeGridPoint_iff_forall_kuhnBarycentricWeight_nonneg {d N : ℕ} {z : Fin d → ℤ} :
    IsCumulativeGridPoint d N z ↔ ∀ i : Fin (d + 1), 0 ≤ kuhnBarycentricWeight d N z i := by
  rw [isCumulativeGridPoint_iff_monotone_kuhnExtendedCoord, Fin.monotone_iff_le_succ]
  exact forall_congr' fun i ↦ ⟨fun h ↦ by rw [kuhnBarycentricWeight_def]; omega,
    fun h ↦ by rw [kuhnBarycentricWeight_def] at h; omega⟩

/-- Every cumulative grid point $z \in V_{d, N}$ has nonnegative integer barycentric weights. -/
theorem kuhnBarycentricWeight_nonneg {d N : ℕ} (z : CumulativeGridPoint d N) (i : Fin (d + 1)) :
    0 ≤ kuhnBarycentricWeight d N z.val i :=
  isCumulativeGridPoint_iff_forall_kuhnBarycentricWeight_nonneg.mp z.property i

/-- Every integer barycentric weight of $z \in V_{d, N}$ is at most $N$. -/
theorem kuhnBarycentricWeight_le_natCast {d N : ℕ} (z : CumulativeGridPoint d N)
    (i : Fin (d + 1)) :
    kuhnBarycentricWeight d N z.val i ≤ (N : ℤ) := by
  rw [← sum_kuhnBarycentricWeight d N z.val]
  exact Finset.single_le_sum (fun j _ ↦ kuhnBarycentricWeight_nonneg z j) (Finset.mem_univ i)

/-- Scaled geometric simplex embedding $\iota_{d, N}(z) = \frac{1}{N} w_N(z) \in \mathbb{R}^{d + 1}$
of a cumulative grid point $z \in V_{d, N}$. -/
noncomputable def kuhnToSimplex {d N : ℕ} (z : CumulativeGridPoint d N) (i : Fin (d + 1)) : ℝ :=
  (kuhnBarycentricWeight d N z.val i : ℝ) / (N : ℝ)

/-- Definitional equation for `kuhnToSimplex`. -/
theorem kuhnToSimplex_def {d N : ℕ} (z : CumulativeGridPoint d N) :
    kuhnToSimplex z = fun i ↦ (kuhnBarycentricWeight d N z.val i : ℝ) / (N : ℝ) := by rfl

/-- Coordinate evaluation formula for `kuhnToSimplex z i`. -/
@[simp, grind =]
theorem kuhnToSimplex_apply {d N : ℕ} (z : CumulativeGridPoint d N) (i : Fin (d + 1)) :
    kuhnToSimplex z i = (kuhnBarycentricWeight d N z.val i : ℝ) / (N : ℝ) := by rfl

/-- Every coordinate of `kuhnToSimplex z` is nonnegative. -/
theorem kuhnToSimplex_nonneg {d N : ℕ} (z : CumulativeGridPoint d N) (i : Fin (d + 1)) :
    0 ≤ kuhnToSimplex z i :=
  div_nonneg (by exact_mod_cast kuhnBarycentricWeight_nonneg z i) (Nat.cast_nonneg N)

/-- For $1 \le N$, the coordinates of `kuhnToSimplex z` sum to $1$. -/
theorem sum_kuhnToSimplex {d N : ℕ} (hN : 1 ≤ N) (z : CumulativeGridPoint d N) :
    ∑ i : Fin (d + 1), kuhnToSimplex z i = 1 := by
  have hsum : (∑ i : Fin (d + 1), (kuhnBarycentricWeight d N z.val i : ℝ)) = (N : ℝ) := by
    exact_mod_cast sum_kuhnBarycentricWeight d N z.val
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [kuhnToSimplex_apply, div_eq_mul_inv, ← Finset.sum_mul]
  rw [hsum, mul_inv_cancel₀ hN0]

/-- For $1 \le N$, `kuhnToSimplex z` belongs to the standard geometric $d$-simplex
`Set.range (fun t : Convexity.StdSimplex ℝ (Fin (d + 1)) ↦ ⇑t.weights)`. -/
theorem kuhnToSimplex_mem_range_weights {d N : ℕ} (hN : 1 ≤ N) (z : CumulativeGridPoint d N) :
    kuhnToSimplex z ∈ Set.range fun t : Convexity.StdSimplex ℝ (Fin (d + 1)) ↦ ⇑t.weights :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
    ⟨kuhnToSimplex_nonneg z, sum_kuhnToSimplex hN z⟩

/-- Bundled `Convexity.StdSimplex ℝ (Fin (d + 1))` point associated to $z \in V_{d, N}$ for
$1 \le N$. -/
noncomputable def kuhnToStdSimplex {d N : ℕ} (hN : 1 ≤ N) (z : CumulativeGridPoint d N) :
    Convexity.StdSimplex ℝ (Fin (d + 1)) where
  weights := Finsupp.equivFunOnFinite.symm (kuhnToSimplex z)
  nonneg i := by simpa using kuhnToSimplex_nonneg z i
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simpa using sum_kuhnToSimplex hN z

/-- Coordinate evaluation of the barycentric weights of `kuhnToStdSimplex hN z`. -/
@[simp, grind =]
theorem weights_kuhnToStdSimplex_apply {d N : ℕ} (hN : 1 ≤ N) (z : CumulativeGridPoint d N)
    (i : Fin (d + 1)) :
    (kuhnToStdSimplex hN z).weights i = kuhnToSimplex z i := by
  simp [kuhnToStdSimplex]

/-- Coercion of `(kuhnToStdSimplex hN z).weights` to a function coincides with `kuhnToSimplex z`. -/
@[simp]
theorem coe_weights_kuhnToStdSimplex {d N : ℕ} (hN : 1 ≤ N) (z : CumulativeGridPoint d N) :
    ⇑(kuhnToStdSimplex hN z).weights = kuhnToSimplex z :=
  funext (weights_kuhnToStdSimplex_apply hN z)

end CumulativeGrid

section KuhnSimplex

/-- The $k$-th vertex $v_k(b, \pi) : \mathrm{Fin}(d) \to \mathbb{Z}$ of the Kuhn $d$-simplex with
base tuple $b : \mathrm{Fin}(d) \to \mathbb{Z}$ and permutation $\pi \in \mathfrak{S}_d$, defined by
$v_k(b, \pi)(r) = b(r) + \mathbf{1}_{\{\pi^{-1}(r) < k\}}$. -/
def kuhnVertex {d : ℕ} (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) (k : Fin (d + 1)) (r : Fin d) :
    ℤ := b r + if (π.symm r : ℕ) < (k : ℕ) then 1 else 0

/-- Definitional equation for `kuhnVertex`. -/
theorem kuhnVertex_def {d : ℕ} (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) :
    kuhnVertex b π = fun (k : Fin (d + 1)) r ↦
      b r + if (π.symm r : ℕ) < (k : ℕ) then 1 else 0 := by rfl

/-- Coordinate evaluation formula for `kuhnVertex b π k r`. -/
@[simp, grind =] theorem kuhnVertex_apply {d : ℕ} (b : Fin d → ℤ) (π : Equiv.Perm (Fin d))
    (k : Fin (d + 1)) (r : Fin d) :
    kuhnVertex b π k r = b r + if (π.symm r : ℕ) < (k : ℕ) then 1 else 0 := by rfl

/-- The initial vertex $v_0(b, \pi)$ of a Kuhn $d$-simplex is the base tuple $b$. -/
@[simp, grind =] theorem kuhnVertex_zero {d : ℕ} (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) :
    kuhnVertex b π 0 = b := by ext r; simp

/-- The final vertex $v_d(b, \pi)$ of a Kuhn $d$-simplex is $b + \mathbf{1}$. -/
@[simp, grind =] theorem kuhnVertex_last {d : ℕ} (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) :
    kuhnVertex b π (Fin.last d) = fun r ↦ b r + 1 := by ext r; simp [(π.symm r).isLt]

/-- Consecutive vertex step identity $v_{k + 1}(b, \pi) - v_k(b, \pi) = e_{\pi(k)}$. -/
theorem kuhnVertex_succ_sub_castSucc {d : ℕ} (b : Fin d → ℤ) (π : Equiv.Perm (Fin d))
    (k : Fin d) :
    kuhnVertex b π k.succ - kuhnVertex b π k.castSucc = Pi.single (π k) 1 := by
  ext r; simp only [Pi.sub_apply, kuhnVertex_apply, add_sub_add_left_eq_sub]
  by_cases hr : r = π k
  · subst hr; simp [π.symm_apply_apply, Fin.val_succ, Fin.val_castSucc]
  · have hne : (π.symm r : ℕ) ≠ (k : ℕ) := fun hval ↦
      hr (by rw [← π.apply_symm_apply r, Fin.ext hval])
    rw [Pi.single_eq_of_ne hr]; simp only [Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega

/-- Coordinate sum formula $\sum_{r = 0}^{d - 1} v_k(b, \pi)(r) = (\sum_r b(r)) + k$. -/
theorem sum_kuhnVertex {d : ℕ} (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) (k : Fin (d + 1)) :
    ∑ r : Fin d, kuhnVertex b π k r = (∑ r : Fin d, b r) + (k : ℤ) := by
  simp only [kuhnVertex_apply, Finset.sum_add_distrib]
  congr 1
  rw [← Equiv.sum_comp π]
  simp only [Equiv.symm_apply_apply, Finset.sum_boole]
  let e : {j : Fin d // (j : ℕ) < (k : ℕ)} ≃ Fin (k : ℕ) :=
    { toFun := fun j ↦ ⟨j.val.val, j.property⟩
      invFun := fun i ↦ ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ k.isLt)⟩, i.isLt⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hc := Fintype.card_congr e
  rw [Fintype.card_fin, Fintype.card_subtype] at hc
  simp [hc]

/-- The coordinate sum $\sum_r v_k(b, \pi)(r)$ is strictly increasing in $k$. -/
theorem strictMono_sum_kuhnVertex {d : ℕ} (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) :
    StrictMono (fun k : Fin (d + 1) ↦ ∑ r : Fin d, kuhnVertex b π k r) := fun k₁ k₂ hk ↦ by
  simp only [sum_kuhnVertex]; have hk' : (k₁ : ℕ) < (k₂ : ℕ) := hk; omega

/-- The $d + 1$ vertices $v_0(b, \pi), \dots, v_d(b, \pi)$ of any Kuhn $d$-simplex are pairwise
distinct. -/
theorem kuhnVertex_injective {d : ℕ} (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) :
    Function.Injective (kuhnVertex b π) :=
  Function.Injective.of_comp (f := fun v : Fin d → ℤ ↦ ∑ r : Fin d, v r)
    (strictMono_sum_kuhnVertex b π).injective

private lemma single_one_int_inj {m : ℕ} {a c : Fin m}
    (h : (Pi.single a (1 : ℤ) : Fin m → ℤ) = Pi.single c (1 : ℤ)) : a = c := by
  by_contra hne
  have happ := congrFun h a
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at happ; omega

private lemma eq_id_of_strictMono_sum {m : ℕ} {f : Fin m → Fin m}
    (hfinj : Function.Injective f)
    {s₁ s₂ : Fin m → ℤ} (hs₁ : StrictMono s₁) (hs₂ : StrictMono s₂)
    (heq : ∀ j : Fin m, s₁ j = s₂ (f j)) : f = id := by
  refine StrictMono.eq_id fun j₁ j₂ hj12 ↦ ?_
  by_contra hnot
  have hfj_lt : f j₂ < f j₁ := lt_of_le_of_ne (not_lt.mp hnot) fun h ↦ hj12.ne (hfinj h.symm)
  have h1 := hs₁ hj12; have h2 := hs₂ hfj_lt
  rw [heq j₁, heq j₂] at h1; omega

/-- A Kuhn $d$-simplex $(b, \pi)$ is uniquely determined by its vertex set
$\{v_0(b, \pi), \dots, v_d(b, \pi)\}$. -/
theorem kuhnVertex_range_eq_iff {d : ℕ} {b₁ b₂ : Fin d → ℤ} {π₁ π₂ : Equiv.Perm (Fin d)} :
    Set.range (kuhnVertex b₁ π₁) = Set.range (kuhnVertex b₂ π₂) ↔ b₁ = b₂ ∧ π₁ = π₂ := by
  refine ⟨fun hrange ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hsub : ∀ k : Fin (d + 1), ∃ ℓ : Fin (d + 1),
      kuhnVertex b₁ π₁ k = kuhnVertex b₂ π₂ ℓ := fun k ↦ by
    obtain ⟨ℓ, hℓ⟩ := hrange ▸ Set.mem_range_self k; exact ⟨ℓ, hℓ.symm⟩
  choose f hf using hsub
  have hfinj : Function.Injective f := fun k₁ k₂ hfk ↦
    kuhnVertex_injective b₁ π₁ (by rw [hf k₁, hf k₂, hfk])
  have hfid : f = id := eq_id_of_strictMono_sum hfinj
    (strictMono_sum_kuhnVertex b₁ π₁) (strictMono_sum_kuhnVertex b₂ π₂)
    (fun k ↦ congrArg (fun v : Fin d → ℤ ↦ ∑ r, v r) (hf k))
  have hall : ∀ k : Fin (d + 1), kuhnVertex b₁ π₁ k = kuhnVertex b₂ π₂ k := fun k ↦ by
    simpa [hfid] using hf k
  have hb : b₁ = b₂ := by simpa using hall 0
  subst hb; refine ⟨rfl, Equiv.ext fun k ↦ single_one_int_inj ?_⟩
  rw [← kuhnVertex_succ_sub_castSucc b₁ π₁ k, ← kuhnVertex_succ_sub_castSucc b₁ π₂ k,
    hall k.succ, hall k.castSucc]

/-- Integer barycentric weight mesh bound: for any two vertices $v_k(b, \pi), v_\ell(b, \pi)$ of a
Kuhn $d$-simplex and any $i \in \mathrm{Fin}(d + 1)$,
$\lvert w_N(v_k(b, \pi))(i) - w_N(v_\ell(b, \pi))(i) \rvert \le 1$. -/
theorem abs_kuhnBarycentricWeight_kuhnVertex_sub_le_one {d : ℕ} (N : ℕ)
    (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) (k ℓ i : Fin (d + 1)) :
    |kuhnBarycentricWeight d N (kuhnVertex b π k) i -
      kuhnBarycentricWeight d N (kuhnVertex b π ℓ) i| ≤ 1 := by
  have h01 : ∀ {k₁ k₂ : Fin (d + 1)}, (k₁ : ℕ) ≤ (k₂ : ℕ) → ∀ p : Fin (d + 2),
      0 ≤ kuhnExtendedCoord d N (kuhnVertex b π k₂) p -
            kuhnExtendedCoord d N (kuhnVertex b π k₁) p ∧
      kuhnExtendedCoord d N (kuhnVertex b π k₂) p -
            kuhnExtendedCoord d N (kuhnVertex b π k₁) p ≤ 1 := by
    intro k₁ k₂ hk12 p; cases p using Fin.cases with
    | zero => simp
    | succ p' =>
      cases p' using Fin.lastCases with
      | last => rw [Fin.succ_last, kuhnExtendedCoord_last, kuhnExtendedCoord_last]; simp
      | cast r =>
        rw [kuhnExtendedCoord_succ_castSucc, kuhnExtendedCoord_succ_castSucc]
        simp only [kuhnVertex_apply]; split_ifs <;> omega
  rw [kuhnBarycentricWeight_def, kuhnBarycentricWeight_def]
  rcases le_total (k : ℕ) (ℓ : ℕ) with hkℓ | hℓk
  · obtain ⟨h1, h2⟩ := h01 hkℓ i.succ; obtain ⟨h3, h4⟩ := h01 hkℓ i.castSucc
    exact abs_le.mpr ⟨by omega, by omega⟩
  · obtain ⟨h1, h2⟩ := h01 hℓk i.succ; obtain ⟨h3, h4⟩ := h01 hℓk i.castSucc
    exact abs_le.mpr ⟨by omega, by omega⟩

/-- A Kuhn $d$-simplex $(b, \pi)$ is a grid Kuhn $d$-simplex at resolution $N$ if all $d + 1$ of its
vertices lie in $V_{d, N}$. -/
def IsGridKuhnSimplex (d N : ℕ) (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) : Prop :=
  ∀ k : Fin (d + 1), IsCumulativeGridPoint d N (kuhnVertex b π k)

/-- Definitional characterization of `IsGridKuhnSimplex d N b π`. -/
theorem isGridKuhnSimplex_def (d N : ℕ) (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) :
    IsGridKuhnSimplex d N b π ↔
      ∀ k : Fin (d + 1), IsCumulativeGridPoint d N (kuhnVertex b π k) := by rfl

/-- Characterization of `IsGridKuhnSimplex d N b π`: every vertex `kuhnVertex b π k` is a
cumulative grid point of resolution $N$. -/
@[simp, grind =]
theorem isGridKuhnSimplex_iff {d N : ℕ} {b : Fin d → ℤ} {π : Equiv.Perm (Fin d)} :
    IsGridKuhnSimplex d N b π ↔
      ∀ k : Fin (d + 1), IsCumulativeGridPoint d N (kuhnVertex b π k) := by rfl

/-- Decidability of `IsGridKuhnSimplex d N b π`. -/
instance instDecidableIsGridKuhnSimplex (d N : ℕ) (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) :
    Decidable (IsGridKuhnSimplex d N b π) :=
  inferInstanceAs (Decidable (∀ _ : Fin (d + 1), _))

/-- In dimension $0$, every pair `(b, π)` is a grid Kuhn $0$-simplex. -/
theorem isGridKuhnSimplex_zero_dim (N : ℕ) (b : Fin 0 → ℤ) (π : Equiv.Perm (Fin 0)) :
    IsGridKuhnSimplex 0 N b π :=
  fun k ↦ isCumulativeGridPoint_zero_dim N (kuhnVertex b π k)

/-- For $1 \le N$, the base `0` with the reverse permutation `Fin.revPerm` is a grid Kuhn
$d$-simplex. -/
theorem isGridKuhnSimplex_zero_revPerm {d N : ℕ} (hN : 1 ≤ N) :
    IsGridKuhnSimplex d N 0 Fin.revPerm := fun k ↦
  ⟨fun _ _ hr ↦ by
    simp only [kuhnVertex_apply, Pi.zero_apply, zero_add, Fin.revPerm_symm, Fin.revPerm_apply]
    have := Fin.rev_le_rev.mpr hr; split_ifs <;> omega,
   fun _ ↦ by simp only [kuhnVertex_apply, Pi.zero_apply, zero_add]; split_ifs <;> omega⟩

/-- Positive non-vacuity witness for `IsGridKuhnSimplex` in positive dimension and resolution. -/
theorem exists_isGridKuhnSimplex (d N : ℕ) :
    ∃ (b : Fin (d + 1) → ℤ) (π : Equiv.Perm (Fin (d + 1))),
      IsGridKuhnSimplex (d + 1) (N + 1) b π :=
  ⟨0, Fin.revPerm, isGridKuhnSimplex_zero_revPerm (Nat.succ_pos N)⟩

/-- Negative non-tautology witness for `IsGridKuhnSimplex` in positive dimension. -/
theorem exists_not_isGridKuhnSimplex (d N : ℕ) :
    ∃ (b : Fin (d + 1) → ℤ) (π : Equiv.Perm (Fin (d + 1))),
      ¬ IsGridKuhnSimplex (d + 1) N b π :=
  ⟨fun _ ↦ -1, 1, fun h ↦ by have h0 := (h 0).2 0; simp only [kuhnVertex_zero] at h0; omega⟩

/-- The $k$-th bundled vertex in `CumulativeGridPoint d N` of a grid Kuhn $d$-simplex `(b, π)`. -/
def gridKuhnVertex {d N : ℕ} {b : Fin d → ℤ} {π : Equiv.Perm (Fin d)}
    (h : IsGridKuhnSimplex d N b π) (k : Fin (d + 1)) : CumulativeGridPoint d N :=
  ⟨kuhnVertex b π k, h k⟩

/-- Underlying integer tuple of `gridKuhnVertex h k`. -/
@[simp, grind =] theorem coe_gridKuhnVertex {d N : ℕ} {b : Fin d → ℤ} {π : Equiv.Perm (Fin d)}
    (h : IsGridKuhnSimplex d N b π) (k : Fin (d + 1)) :
    (gridKuhnVertex h k).val = kuhnVertex b π k := rfl

/-- Injectivity of `gridKuhnVertex h` on `Fin (d + 1)`. -/
theorem gridKuhnVertex_injective {d N : ℕ} {b : Fin d → ℤ} {π : Equiv.Perm (Fin d)}
    (h : IsGridKuhnSimplex d N b π) : Function.Injective (gridKuhnVertex h) :=
  fun _ _ heq ↦ kuhnVertex_injective b π (congrArg Subtype.val heq)

/-- Coordinate mesh bound on $\Delta^d$: for $1 \le N$ and any grid Kuhn $d$-simplex $(b, \pi)$ at
resolution $N$, any two of its vertices satisfy
$\lvert \iota_{d, N}(v_k)(i) - \iota_{d, N}(v_\ell)(i) \rvert \le 1 / N$. -/
theorem abs_kuhnToSimplex_gridKuhnVertex_sub_le {d N : ℕ} (hN : 1 ≤ N)
    {b : Fin d → ℤ} {π : Equiv.Perm (Fin d)} (h : IsGridKuhnSimplex d N b π)
    (k ℓ i : Fin (d + 1)) :
    |kuhnToSimplex (gridKuhnVertex h k) i - kuhnToSimplex (gridKuhnVertex h ℓ) i| ≤
      1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [kuhnToSimplex_apply, kuhnToSimplex_apply, ← sub_div, abs_div, abs_of_pos hNpos]
  refine div_le_div_of_nonneg_right ?_ hNpos.le
  exact_mod_cast abs_kuhnBarycentricWeight_kuhnVertex_sub_le_one N b π k ℓ i

/-- The $(d + 1)$-element `Finset` of vertices of a grid Kuhn $d$-simplex `(b, π)`. -/
def gridKuhnSimplexFinset {d N : ℕ} {b : Fin d → ℤ} {π : Equiv.Perm (Fin d)}
    (h : IsGridKuhnSimplex d N b π) : Finset (CumulativeGridPoint d N) :=
  Finset.univ.image (gridKuhnVertex h)

/-- Definitional equation for `gridKuhnSimplexFinset`. -/
theorem gridKuhnSimplexFinset_def {d N : ℕ} {b : Fin d → ℤ} {π : Equiv.Perm (Fin d)}
    (h : IsGridKuhnSimplex d N b π) :
    gridKuhnSimplexFinset h = Finset.univ.image (gridKuhnVertex h) := by rfl

/-- Membership in `gridKuhnSimplexFinset h`: `z` is a vertex iff `z = gridKuhnVertex h k` for
some `k : Fin (d + 1)`. -/
@[simp, grind =]
theorem mem_gridKuhnSimplexFinset_iff {d N : ℕ} {b : Fin d → ℤ} {π : Equiv.Perm (Fin d)}
    {h : IsGridKuhnSimplex d N b π} {z : CumulativeGridPoint d N} :
    z ∈ gridKuhnSimplexFinset h ↔ ∃ k : Fin (d + 1), gridKuhnVertex h k = z := by
  simp [gridKuhnSimplexFinset]

/-- Every `gridKuhnSimplexFinset h` has cardinality $d + 1$. -/
@[simp] theorem card_gridKuhnSimplexFinset {d N : ℕ} {b : Fin d → ℤ} {π : Equiv.Perm (Fin d)}
    (h : IsGridKuhnSimplex d N b π) :
    (gridKuhnSimplexFinset h).card = d + 1 := by
  rw [gridKuhnSimplexFinset, Finset.card_image_of_injective _ (gridKuhnVertex_injective h),
    Finset.card_fin]

/-- Every `gridKuhnSimplexFinset h` is nonempty. -/
theorem gridKuhnSimplexFinset_nonempty {d N : ℕ} {b : Fin d → ℤ} {π : Equiv.Perm (Fin d)}
    (h : IsGridKuhnSimplex d N b π) :
    (gridKuhnSimplexFinset h).Nonempty :=
  Finset.card_pos.mp (by rw [card_gridKuhnSimplexFinset]; omega)

/-- Two grid Kuhn $d$-simplices have the same vertex `Finset` if and only if they have the same base
tuple and permutation. -/
theorem gridKuhnSimplexFinset_eq_iff {d N : ℕ} {b₁ b₂ : Fin d → ℤ}
    {π₁ π₂ : Equiv.Perm (Fin d)}
    (h₁ : IsGridKuhnSimplex d N b₁ π₁) (h₂ : IsGridKuhnSimplex d N b₂ π₂) :
    gridKuhnSimplexFinset h₁ = gridKuhnSimplexFinset h₂ ↔ b₁ = b₂ ∧ π₁ = π₂ := by
  rw [← kuhnVertex_range_eq_iff]
  have himg : ∀ {b : Fin d → ℤ} {π : Equiv.Perm (Fin d)} (h : IsGridKuhnSimplex d N b π),
      Subtype.val '' (gridKuhnSimplexFinset h : Set (CumulativeGridPoint d N)) =
        Set.range (kuhnVertex b π) := fun h ↦ by
    ext v; simp [mem_gridKuhnSimplexFinset_iff]
  refine ⟨fun hfin ↦ by rw [← himg h₁, ← himg h₂, hfin], fun hrange ↦ ?_⟩
  rw [← himg h₁, ← himg h₂] at hrange
  exact Finset.coe_injective (Set.image_injective.mpr Subtype.val_injective hrange)

end KuhnSimplex
