module

public import PaperLib.Topology.Compactness.Metacompact
public import PaperLib.Topology.Dimension.InductiveDimension

import PaperLib.Topology.Dimension.EuclideanDimension
import PaperLib.Topology.Dimension.TotallyNormal
import PaperLib.Topology.Dimension.ZeroDimensional
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# Local Covering Dimension and Non-Compact Interval Products

Dowker's local covering dimension $\mathrm{locdim}\,X$, coincidence $\mathrm{locdim}\,X = \dim X$ on
paracompact and metacompact (weakly paracompact) normal spaces, dyadic-ternary unit bricks on
$[0, 1]$, countable locally finite open shrinking, interval product bounds
$\dim(X \times J) \le \dim X + 1$ for paracompact $R_1$ spaces $X$, and exact dimensions of
$\mathbb{R}$, $[a, b]$, and $(a, b)$.

## Main declarations
- `HasLocalCoveringDimLT`, `HasLocalCoveringDimLE`, `localCoveringDim`, `localCoveringDim_le_iff`,
  `localCoveringDim_eq_coveringDim_of_paracompact`,
  `localCoveringDim_eq_coveringDim_of_metacompact_normal`.
- `dyadicTernaryNode`, `closedUnitBrick`, `LocallyFinite.exists_open_shrinking_of_hasCoveringDimLT`,
  `coveringDim_prod_Icc_le`, `coveringDim_prod_real_le`, `coveringDim_prod_Ioo_le`,
  `coveringDim_real`, `localCoveringDim_real`, `smallInductiveDimension_real`,
  `largeInductiveDimension_real`, `coveringDim_Icc_of_lt`, `coveringDim_Ioo_of_lt`.

## References

* Dmitry Kerner, Rodrigo Mendes, *Fast vanishing cycles on perturbations of complex
  weighted-homogeneous complete intersection germs*, arXiv:2311.13423 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section
open Function Order Set Filter Topology TopologicalSpace

section LocalCoveringDimension
section Defs
variable (X : Type*) [TopologicalSpace X]
/-- Every $x \in X$ has a closed neighborhood $V \in \mathcal{N}(x)$ with `HasCoveringDimLT V m`. -/
def HasLocalCoveringDimLT (m : ℕ) : Prop :=
  ∀ x : X, ∃ V : Set X, V ∈ 𝓝 x ∧ IsClosed V ∧ HasCoveringDimLT V m

/-- Definitional characterization of `HasLocalCoveringDimLT`. -/
theorem hasLocalCoveringDimLT_def (m : ℕ) : HasLocalCoveringDimLT X m =
    ∀ x : X, ∃ V : Set X, V ∈ 𝓝 x ∧ IsClosed V ∧ HasCoveringDimLT V m := rfl

/-- $X$ has local covering dimension at most $n$ if `HasLocalCoveringDimLT X (n + 1)` holds. -/
abbrev HasLocalCoveringDimLE (n : ℕ) : Prop := HasLocalCoveringDimLT X (n + 1)

/-- Dowker's local covering dimension $\mathrm{locdim}\,X$. -/
noncomputable def localCoveringDim : WithBot ℕ∞ :=
  sInf {d : WithBot ℕ∞ | ∀ m : ℕ, d < m → HasLocalCoveringDimLT X m}

/-- Definitional formula for `localCoveringDim`. -/
theorem localCoveringDim_def :
    localCoveringDim X = sInf {d : WithBot ℕ∞ | ∀ m : ℕ, d < m → HasLocalCoveringDimLT X m} := rfl
end Defs
section Galois
variable {X : Type*} [TopologicalSpace X]
/-- Closed-neighborhood characterization of `HasLocalCoveringDimLT`. -/
@[grind =] theorem hasLocalCoveringDimLT_iff {m : ℕ} : HasLocalCoveringDimLT X m ↔
    ∀ x : X, ∃ V : Set X, V ∈ 𝓝 x ∧ IsClosed V ∧ HasCoveringDimLT V m := Iff.rfl

/-- Open-closure characterization of `HasLocalCoveringDimLT`. -/
theorem hasLocalCoveringDimLT_iff_exists_isOpen_closure {m : ℕ} : HasLocalCoveringDimLT X m ↔
    ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ HasCoveringDimLT (closure U) m where
  mp h x := let ⟨_, hVn, hVc, hVd⟩ := h x; let ⟨U, hUV, hUo, hxU⟩ := mem_nhds_iff.mp hVn
    ⟨U, hUo, hxU, isClosed_closure.hasCoveringDimLT_of_subset (closure_minimal hUV hVc) hVd⟩
  mpr h x := let ⟨U, hUo, hxU, hUd⟩ := h x
    ⟨closure U, mem_of_superset (hUo.mem_nhds hxU) subset_closure, isClosed_closure, hUd⟩

/-- Monotonicity of `HasLocalCoveringDimLT` in the multiplicity bound. -/
theorem HasLocalCoveringDimLT.mono {m n : ℕ} (hmn : m ≤ n) (h : HasLocalCoveringDimLT X m) :
    HasLocalCoveringDimLT X n := fun x ↦ let ⟨V, hVn, hVc, hVd⟩ := h x; ⟨V, hVn, hVc, hVd.mono hmn⟩

/-- Monotonicity of `HasLocalCoveringDimLE` in the dimension bound. -/
theorem HasLocalCoveringDimLE.mono {m n : ℕ} (hmn : m ≤ n) (h : HasLocalCoveringDimLE X m) :
    HasLocalCoveringDimLE X n := HasLocalCoveringDimLT.mono (Nat.add_le_add_right hmn 1) h

/-- `HasLocalCoveringDimLT X 0` holds if and only if $X$ is empty. -/
@[grind =] theorem hasLocalCoveringDimLT_zero_iff : HasLocalCoveringDimLT X 0 ↔ IsEmpty X where
  mp h := ⟨fun x ↦ let ⟨_, hVn, _, hVd⟩ := h x
    (hasCoveringDimLT_zero_iff.mp hVd).false ⟨x, mem_of_mem_nhds hVn⟩⟩
  mpr h x := h.elim x

variable (X) in
/-- Every empty space satisfies `HasLocalCoveringDimLT X m` for all $m \in \mathbb{N}$. -/
theorem hasLocalCoveringDimLT_of_isEmpty [IsEmpty X] (m : ℕ) : HasLocalCoveringDimLT X m :=
  (hasLocalCoveringDimLT_zero_iff.mpr ‹_›).mono (Nat.zero_le m)

private lemma hasLocalCoveringDimLT_of_localCoveringDim_lt {m : ℕ} (h : localCoveringDim X < m) :
    HasLocalCoveringDimLT X m := by
  by_contra hm; exact h.not_ge (le_sInf fun _ ha ↦ not_lt.mp fun hlt ↦ hm (ha m hlt))

/-- For $n \in \mathbb{N}$, $\mathrm{locdim}\,X \le n$ iff `HasLocalCoveringDimLE X n` holds. -/
theorem localCoveringDim_le_iff {n : ℕ} : localCoveringDim X ≤ n ↔ HasLocalCoveringDimLE X n :=
  ⟨fun h ↦ hasLocalCoveringDimLT_of_localCoveringDim_lt
      (h.trans_lt (by exact_mod_cast n.lt_succ_self)),
    fun h ↦ sInf_le fun _ hm ↦ HasLocalCoveringDimLT.mono (by simpa using hm) h⟩

/-- For $m \in \mathbb{N}$, $\mathrm{locdim}\,X < m$ iff `HasLocalCoveringDimLT X m` holds. -/
theorem localCoveringDim_lt_iff {m : ℕ} : localCoveringDim X < m ↔ HasLocalCoveringDimLT X m :=
  ⟨hasLocalCoveringDimLT_of_localCoveringDim_lt, fun h ↦ match m with
    | 0 => (show localCoveringDim X ≤ ⊥ from sInf_le fun _ _ ↦ h.mono (Nat.zero_le _)).trans_lt
        (by simp)
    | m + 1 => (localCoveringDim_le_iff.mpr h).trans_lt (by exact_mod_cast m.lt_succ_self)⟩

/-- Exact evaluation `localCoveringDim X = n` from upper and negated lower bounds. -/
theorem localCoveringDim_eq (n : ℕ) (hle : HasLocalCoveringDimLE X n)
    (hlt : ¬ HasLocalCoveringDimLT X n) : localCoveringDim X = n :=
  (localCoveringDim_le_iff.mpr hle).antisymm (not_lt.mp (localCoveringDim_lt_iff.not.mpr hlt))

/-- The local covering dimension of $X$ equals $\bot$ if and only if $X$ is empty. -/
@[simp, grind =] theorem localCoveringDim_eq_bot_iff : localCoveringDim X = ⊥ ↔ IsEmpty X := by
  simp_rw [← hasLocalCoveringDimLT_zero_iff, ← localCoveringDim_lt_iff, WithBot.lt_coe_bot.symm,
    bot_eq_zero', Nat.cast_zero, WithBot.coe_zero]

variable (X) in
/-- The local covering dimension of an empty space is $\bot$. -/
@[simp, grind =] theorem localCoveringDim_of_isEmpty [IsEmpty X] : localCoveringDim X = ⊥ :=
  localCoveringDim_eq_bot_iff.mpr ‹_›

/-- Extended-codomain open-closure criterion for `localCoveringDim X ≤ d`. -/
theorem localCoveringDim_le_iff_forall_exists_isOpen {d : WithBot ℕ∞} : localCoveringDim X ≤ d ↔
    ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ coveringDim (closure U) ≤ d := by
  cases d using WithBot.recBotCoe with
  | bot => rw [le_bot_iff, localCoveringDim_eq_bot_iff]; exact ⟨fun h x ↦ h.elim x, fun h ↦
      ⟨fun x ↦ let ⟨_, _, hxU, hbot⟩ := h x
        (coveringDim_eq_bot_iff.mp (le_bot_iff.mp hbot)).false ⟨x, subset_closure hxU⟩⟩⟩
  | coe a => cases a using ENat.recTopCoe with
    | top => exact ⟨fun _ x ↦ ⟨univ, isOpen_univ, mem_univ x, le_top⟩, fun _ ↦ le_top⟩
    | coe n =>
      simp_rw [show (↑(↑n : ℕ∞) : WithBot ℕ∞) = (n : WithBot ℕ∞) from rfl, localCoveringDim_le_iff,
        hasLocalCoveringDimLT_iff_exists_isOpen_closure, coveringDim_le_iff]
end Galois
section HomeomorphAndComparison
private lemma hasLocalCoveringDimLT_of_homeomorph {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (f : A ≃ₜ B) {m : ℕ} (h : HasLocalCoveringDimLT B m) :
    HasLocalCoveringDimLT A m := fun a ↦ let ⟨V, hVn, hVc, hVd⟩ := h (f a)
  have he : (f ⁻¹' V : Set A) ≃ₜ V := ((f.symm.image V).trans (Homeomorph.setCongr
    (Set.ext fun x ↦ ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun hx ↦ ⟨f x, hx, by simp⟩⟩))).symm
  ⟨f ⁻¹' V, f.continuous.continuousAt hVn, hVc.preimage f.continuous,
    (he.hasCoveringDimLT m).mpr hVd⟩
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
/-- Homeomorphic spaces satisfy `HasLocalCoveringDimLT` for the same bounds. -/
protected theorem Homeomorph.hasLocalCoveringDimLT (e : X ≃ₜ Y) (m : ℕ) :
    HasLocalCoveringDimLT X m ↔ HasLocalCoveringDimLT Y m :=
  ⟨hasLocalCoveringDimLT_of_homeomorph e.symm, hasLocalCoveringDimLT_of_homeomorph e⟩

/-- Homeomorphic spaces satisfy `HasLocalCoveringDimLE` for the same bounds. -/
protected theorem Homeomorph.hasLocalCoveringDimLE (e : X ≃ₜ Y) (n : ℕ) :
    HasLocalCoveringDimLE X n ↔ HasLocalCoveringDimLE Y n := e.hasLocalCoveringDimLT (n + 1)

/-- Dowker's local covering dimension is invariant under homeomorphisms. -/
protected theorem Homeomorph.localCoveringDim_congr (e : X ≃ₜ Y) :
    localCoveringDim X = localCoveringDim Y :=
  congrArg sInf (Set.ext fun _ ↦ forall₂_congr fun m _ ↦ e.hasLocalCoveringDimLT m)

/-- Global `HasCoveringDimLT X m` implies `HasLocalCoveringDimLT X m`. -/
theorem HasCoveringDimLT.hasLocalCoveringDimLT {m : ℕ} (h : HasCoveringDimLT X m) :
    HasLocalCoveringDimLT X m :=
  fun _ ↦ ⟨univ, univ_mem, isClosed_univ, ((Homeomorph.Set.univ X).hasCoveringDimLT m).mpr h⟩

/-- Global `HasCoveringDimLE X n` implies `HasLocalCoveringDimLE X n`. -/
theorem HasCoveringDimLE.hasLocalCoveringDimLE {n : ℕ} (h : HasCoveringDimLE X n) :
    HasLocalCoveringDimLE X n := h.hasLocalCoveringDimLT

variable (X) in
/-- Unconditionally on any topological space $X$, $\mathrm{locdim}\,X \le \dim X$. -/
theorem localCoveringDim_le_coveringDim : localCoveringDim X ≤ coveringDim X :=
  sInf_le_sInf fun _ hd m hm ↦ (hd m hm).hasLocalCoveringDimLT

/-- The real line satisfies `HasCoveringDimLE ℝ 1`. -/
theorem hasCoveringDimLE_real_one : HasCoveringDimLE ℝ 1 :=
  ((Homeomorph.funUnique (Fin 1) ℝ).hasCoveringDimLE 1).mp (hasCoveringDimLE_pi_real 1)

/-- Positive `[Nontrivial]` witness: $\mathbb{R}$ satisfies `HasLocalCoveringDimLE ℝ 1`. -/
theorem hasLocalCoveringDimLE_real_one : HasLocalCoveringDimLE ℝ 1 :=
  hasCoveringDimLE_real_one.hasLocalCoveringDimLE

/-- Negative `[Nontrivial]` witness: $\mathbb{R}$ does not satisfy `HasLocalCoveringDimLT ℝ 0`. -/
theorem not_hasLocalCoveringDimLT_real_zero : ¬ HasLocalCoveringDimLT ℝ 0 :=
  hasLocalCoveringDimLT_zero_iff.not.mpr (not_isEmpty_of_nonempty ℝ)

/-- Negative witness: `FinThreeWedge` fails `HasLocalCoveringDimLE FinThreeWedge 0`. -/
theorem not_hasLocalCoveringDimLE_finThreeWedge_zero : ¬ HasLocalCoveringDimLE FinThreeWedge 0 :=
    fun h ↦ by
  obtain ⟨V, hVn, hVc, hVd⟩ := h 2; have h2V : (2 : FinThreeWedge) ∈ V := mem_of_mem_nhds hVn
  obtain ⟨h0, h1⟩ := FinThreeWedge.isOpen_iff.mp hVc.isOpen_compl
  have h0V : (0 : FinThreeWedge) ∈ V := by_contra fun h0c ↦ h0 h0c h2V
  have h1V : (1 : FinThreeWedge) ∈ V := by_contra fun h1c ↦ h1 h1c h2V
  have hV : V = univ := eq_univ_of_forall fun x ↦ by fin_cases x <;> assumption
  subst hV; exact not_hasCoveringDimLE_finThreeWedge_zero
    (((Homeomorph.Set.univ FinThreeWedge).hasCoveringDimLE 0).mp hVd)
end HomeomorphAndComparison
section LocalToGlobal
variable {X : Type*} [TopologicalSpace X]
/-- On a paracompact space $X$, `HasLocalCoveringDimLT X m` holds iff `HasCoveringDimLT X m`. -/
theorem hasLocalCoveringDimLT_iff_hasCoveringDimLT_of_paracompact [ParacompactSpace X] {m : ℕ} :
    HasLocalCoveringDimLT X m ↔ HasCoveringDimLT X m where
  mp h := by
    choose U hUo hxU hUdim using hasLocalCoveringDimLT_iff_exists_isOpen_closure.mp h
    obtain ⟨W, _, hWcov, hW_lf, hWU⟩ := precise_refinement U hUo
      (eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, hxU x⟩)
    exact hW_lf.closure.hasCoveringDimLT_of_isClosed_cover (fun _ ↦ isClosed_closure)
      (eq_univ_of_forall fun x ↦
        let ⟨y, hxy⟩ := mem_iUnion.mp (hWcov ▸ mem_univ x); mem_iUnion.mpr ⟨y, subset_closure hxy⟩)
      fun y ↦ isClosed_closure.hasCoveringDimLT_of_subset (closure_mono (hWU y)) (hUdim y)
  mpr := HasCoveringDimLT.hasLocalCoveringDimLT

/-- On a metacompact (weakly paracompact) normal space $X$,
`HasLocalCoveringDimLT X m ↔ HasCoveringDimLT X m`. -/
theorem hasLocalCoveringDimLT_iff_hasCoveringDimLT_of_metacompact_normal
    [MetacompactSpace X] [NormalSpace X] {m : ℕ} :
    HasLocalCoveringDimLT X m ↔ HasCoveringDimLT X m where
  mp h := by
    choose U hUo hxU hUdim using hasLocalCoveringDimLT_iff_exists_isOpen_closure.mp h
    exact hasCoveringDimLT_of_isOpen_cover_closure_of_metacompact hUo
      (eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, hxU x⟩) hUdim
  mpr := HasCoveringDimLT.hasLocalCoveringDimLT

/-- Negative `[Nontrivial]` witness: $\mathbb{R}$ does not satisfy `HasLocalCoveringDimLE ℝ 0`. -/
theorem not_hasLocalCoveringDimLE_real_zero : ¬ HasLocalCoveringDimLE ℝ 0 :=
  hasLocalCoveringDimLT_iff_hasCoveringDimLT_of_paracompact.not.mpr
    not_hasCoveringDimLE_zero_of_preconnectedSpace
variable (X)
/-- **Local-to-global covering dimension equality** on paracompact spaces. -/
theorem localCoveringDim_eq_coveringDim_of_paracompact [ParacompactSpace X] :
    localCoveringDim X = coveringDim X := congrArg sInf (Set.ext fun _ ↦
    forall₂_congr fun _ _ ↦ hasLocalCoveringDimLT_iff_hasCoveringDimLT_of_paracompact)

/-- **Dowker's local-to-global covering dimension theorem** on metacompact (weakly paracompact)
normal spaces. -/
theorem localCoveringDim_eq_coveringDim_of_metacompact_normal [MetacompactSpace X]
    [NormalSpace X] : localCoveringDim X = coveringDim X := congrArg sInf (Set.ext fun _ ↦
    forall₂_congr fun _ _ ↦ hasLocalCoveringDimLT_iff_hasCoveringDimLT_of_metacompact_normal)
end LocalToGlobal
end LocalCoveringDimension

section DyadicTernaryBricksAndShrinking
/-- The dyadic-ternary division node $\xi(r, M, q) = (q + 3^{-(r+1)}) / 2^M \in \mathbb{R}$. -/
noncomputable def dyadicTernaryNode (r M q : ℕ) : ℝ :=
  ((q : ℝ) + ((3 : ℝ) ^ (r + 1))⁻¹) / (2 : ℝ) ^ M

/-- Definitional formula for `dyadicTernaryNode`. -/
theorem dyadicTernaryNode_def (r M q : ℕ) :
    dyadicTernaryNode r M q = ((q : ℝ) + ((3 : ℝ) ^ (r + 1))⁻¹) / (2 : ℝ) ^ M := rfl

/-- Left endpoint $\ell(r, M, q)$ ($0$ at $q = 0$, and $\xi(r, M, q - 1)$ for $q \ge 1$). -/
noncomputable def unitBrickLeft (r M q : ℕ) : ℝ :=
  if q = 0 then 0 else dyadicTernaryNode r M (q - 1)

/-- Definitional formula for `unitBrickLeft`. -/
theorem unitBrickLeft_def (r M q : ℕ) :
    unitBrickLeft r M q = if q = 0 then 0 else dyadicTernaryNode r M (q - 1) := rfl

/-- At $q = 0$, `unitBrickLeft r M 0` equals $0$. -/
@[simp, grind =] theorem unitBrickLeft_zero (r M : ℕ) : unitBrickLeft r M 0 = 0 := rfl

/-- At $q + 1$, `unitBrickLeft r M (q + 1)` equals `dyadicTernaryNode r M q`. -/
@[simp, grind =] theorem unitBrickLeft_succ (r M q : ℕ) :
    unitBrickLeft r M (q + 1) = dyadicTernaryNode r M q := by simp [unitBrickLeft]

/-- Right endpoint $\rho(r, M, q)$ ($1$ at $q = 2^M$, and $\xi(r, M, q)$ for $q \neq 2^M$). -/
noncomputable def unitBrickRight (r M q : ℕ) : ℝ := if q = 2 ^ M then 1 else dyadicTernaryNode r M q

/-- Definitional formula for `unitBrickRight`. -/
theorem unitBrickRight_def (r M q : ℕ) :
    unitBrickRight r M q = if q = 2 ^ M then 1 else dyadicTernaryNode r M q := rfl

/-- At $q = 2^M$, `unitBrickRight r M (2 ^ M)` equals $1$. -/
@[simp, grind =] theorem unitBrickRight_self (r M : ℕ) : unitBrickRight r M (2 ^ M) = 1 :=
  ite_eq_left rfl

/-- For $q \neq 2^M$, `unitBrickRight r M q` equals `dyadicTernaryNode r M q`. -/
@[simp, grind =] theorem unitBrickRight_of_ne (r M : ℕ) {q : ℕ} (hq : q ≠ 2 ^ M) :
    unitBrickRight r M q = dyadicTernaryNode r M q := ite_eq_right hq

/-- The closed unit brick $B_{r, M, q} = [0, 1] \cap [\ell(r, M, q), \rho(r, M, q)]$. -/
noncomputable def closedUnitBrick (r M q : ℕ) : Set ℝ :=
  Icc 0 1 ∩ Icc (unitBrickLeft r M q) (unitBrickRight r M q)

/-- Definitional formula for `closedUnitBrick`. -/
theorem closedUnitBrick_def (r M q : ℕ) :
    closedUnitBrick r M q = Icc 0 1 ∩ Icc (unitBrickLeft r M q) (unitBrickRight r M q) := rfl

/-- Membership criterion for `closedUnitBrick r M q`. -/
@[simp, grind =] theorem mem_closedUnitBrick_iff {r M q : ℕ} {t : ℝ} : t ∈ closedUnitBrick r M q ↔
    (0 ≤ t ∧ t ≤ 1) ∧ unitBrickLeft r M q ≤ t ∧ t ≤ unitBrickRight r M q := Iff.rfl

/-- Every closed unit brick $B_{r, M, q}$ is closed in $\mathbb{R}$. -/
theorem isClosed_closedUnitBrick (r M q : ℕ) : IsClosed (closedUnitBrick r M q) :=
  isClosed_Icc.inter isClosed_Icc

private lemma dyadicTernaryNode_bounds (r M q : ℕ) :
    (q : ℝ) / (2 : ℝ) ^ M < dyadicTernaryNode r M q ∧
      dyadicTernaryNode r M q < ((q : ℝ) + 1) / (2 : ℝ) ^ M := by
  have hpos : 0 < ((3 : ℝ) ^ (r + 1))⁻¹ := by positivity
  have hlt1 : ((3 : ℝ) ^ (r + 1))⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num : (1 : ℝ) < 3) (Nat.succ_ne_zero r))
  exact ⟨div_lt_div_of_pos_right (by linarith) (by positivity),
    div_lt_div_of_pos_right (by linarith) (by positivity)⟩

private lemma dyadicTernaryNode_pos (r M q : ℕ) : 0 < dyadicTernaryNode r M q :=
  (div_nonneg (Nat.cast_nonneg q) (by positivity)).trans_lt (dyadicTernaryNode_bounds r M q).1

private lemma dyadicTernaryNode_strictMono (r M : ℕ) : StrictMono (dyadicTernaryNode r M) :=
  fun q₁ q₂ hlt ↦ ((dyadicTernaryNode_bounds r M q₁).2.trans_le (div_le_div_of_nonneg_right
    (by exact_mod_cast hlt) (by positivity))).trans (dyadicTernaryNode_bounds r M q₂).1

private lemma dyadicTernaryNode_lt_one {r M q : ℕ} (hq : q < 2 ^ M) :
    dyadicTernaryNode r M q < 1 := (dyadicTernaryNode_bounds r M q).2.trans_le
  ((div_le_one (by positivity)).mpr (by exact_mod_cast hq))

/-- Positive witness: $0 \in B_{r, M, 0}$ for all $r, M \in \mathbb{N}$. -/
theorem zero_mem_closedUnitBrick_zero (r M : ℕ) : (0 : ℝ) ∈ closedUnitBrick r M 0 :=
  ⟨⟨le_rfl, zero_le_one⟩, le_rfl,
    (unitBrickRight_of_ne r M (Nat.two_pow_pos M).ne).symm ▸ (dyadicTernaryNode_pos r M 0).le⟩

/-- Negative witness: $1 \notin B_{r, M, 0}$ for all $r, M \in \mathbb{N}$. -/
theorem one_notMem_closedUnitBrick_zero (r M : ℕ) : (1 : ℝ) ∉ closedUnitBrick r M 0 := fun h ↦
  not_lt_of_ge (by simpa [unitBrickRight_of_ne r M (Nat.two_pow_pos M).ne] using h.2.2)
    (dyadicTernaryNode_lt_one (Nat.two_pow_pos M))

/-- **Countable locally finite open shrinking lemma** under `HasCoveringDimLT X m`. -/
theorem LocallyFinite.exists_open_shrinking_of_hasCoveringDimLT {X : Type*} [TopologicalSpace X]
    {H : ℕ → Set X} (hLF : LocallyFinite H) (hH_open : ∀ r, IsOpen (H r))
    (hH_cov : (⋃ r, H r) = univ) {m : ℕ} (hX : HasCoveringDimLT X m) :
    ∃ V : ℕ → Set X, LocallyFinite V ∧ (∀ r, IsOpen (V r)) ∧ (∀ r, V r ⊆ H r) ∧
      (⋃ r, V r) = univ ∧ ∀ x : X, {r : ℕ | x ∈ V r}.ncard ≤ m := by
  classical
  let A (N : ℕ) : Set X := (⋃ r ≥ N, H r)ᶜ
  have hAc (N : ℕ) : IsClosed (A N) :=
    (isOpen_iUnion fun r ↦ isOpen_iUnion fun _ ↦ hH_open r).isClosed_compl
  have hA_mono {N M : ℕ} (hNM : N ≤ M) : A N ⊆ A M := compl_subset_compl.mpr fun _ hx ↦
    let ⟨r, hrM, hxr⟩ := mem_iUnion₂.mp hx; mem_iUnion₂.mpr ⟨r, hNM.trans hrM, hxr⟩
  have hA_int_cov (x : X) : ∃ N : ℕ, x ∈ interior (A N) :=
    let ⟨t, ht, hf⟩ := hLF x; ⟨hf.toFinset.sup (fun n ↦ n) + 1, mem_interior_iff_mem_nhds.mpr
      (mem_of_superset ht fun y hyt hxU ↦ let ⟨r, hrN, hyr⟩ := mem_iUnion₂.mp hxU
        absurd (Finset.le_sup (f := fun n ↦ n) (hf.mem_toFinset.mpr ⟨y, hyr, hyt⟩)) (by omega))⟩
  let B (N : ℕ) : Set X := A (N + 1) \ interior (A N)
  have hBc (N : ℕ) : IsClosed (B N) := (hAc (N + 1)).sdiff isOpen_interior
  let State (N : ℕ) :=
    {W : ℕ → Set X // (∀ r, IsOpen (W r)) ∧ (⋃ r, W r) = univ ∧ ∀ r ≥ N, W r = H r}
  have hex_step (N : ℕ) (st : State N) : ∃ st' : State (N + 1), (∀ r, st'.val r ⊆ st.val r) ∧
      (∀ y ∈ B N, {r : ℕ | y ∈ st'.val r}.ncard ≤ m) ∧
      ∀ y ∉ B N, ∀ r, y ∈ st'.val r ↔ y ∈ st.val r := by
    obtain ⟨W, hWo, hWcov, hWeq⟩ := st
    let U : Fin (N + 2) → Set X := fun i ↦ if i.val < N + 1 then W i.val else ⋃ r ≥ N + 1, H r
    have hUo (i : Fin (N + 2)) : IsOpen (U i) := by
      dsimp only [U]; split_ifs <;>
        [exact hWo i.val; exact isOpen_iUnion fun r ↦ isOpen_iUnion fun _ ↦ hH_open r]
    have hUcov : (⋃ i, U i) = univ := eq_univ_of_forall fun x ↦ by
      obtain ⟨r, hxr⟩ := mem_iUnion.mp (hWcov ▸ mem_univ x)
      by_cases hr : r < N + 1
      · exact mem_iUnion.mpr ⟨⟨r, Nat.lt_succ_of_lt hr⟩, by dsimp [U]; rwa [ite_eq_left hr]⟩
      · refine mem_iUnion.mpr ⟨Fin.last (N + 1), ?_⟩; dsimp [U]; rw [ite_eq_right (Nat.lt_irrefl _)]
        exact mem_iUnion₂.mpr ⟨r, Nat.not_lt.mp hr, hWeq r (by omega) ▸ hxr⟩
    obtain ⟨U', hU'o, hU'U, hU'cov, hU'card, hU'out⟩ :=
      (hBc N).exists_open_shrinking_on_subset ((hBc N).hasCoveringDimLT hX) U hUo hUcov
    let W' : ℕ → Set X := fun r ↦ if hr : r < N + 1 then U' ⟨r, Nat.lt_succ_of_lt hr⟩ else H r
    refine ⟨⟨W', fun r ↦ by dsimp only [W']; split_ifs <;> [exact hU'o _; exact hH_open r],
      eq_univ_of_forall fun x ↦ ?_, fun r hr ↦ dite_eq_right (Nat.not_lt.mpr hr)⟩,
      fun r ↦ ?_, fun y hyB ↦ ?_, fun y hyB r ↦ ?_⟩
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hU'cov ▸ mem_univ x); by_cases hi : i.val < N + 1
      · exact mem_iUnion.mpr ⟨i.val, by dsimp only [W']; rwa [dite_eq_left hi]⟩
      · have hxU := hU'U i hxi; dsimp only [U] at hxU; rw [ite_eq_right hi] at hxU
        obtain ⟨r, hrN, hxr⟩ := mem_iUnion₂.mp hxU
        exact mem_iUnion.mpr ⟨r, by dsimp only [W']; rwa [dite_eq_right (Nat.not_lt.mpr hrN)]⟩
    · dsimp only [W']; split_ifs with hr
      · exact (hU'U ⟨r, Nat.lt_succ_of_lt hr⟩).trans (by dsimp [U]; rw [ite_eq_left hr])
      · rw [hWeq r (by omega)]
    · have hsub : {r : ℕ | y ∈ W' r} ⊆ Fin.val '' {i : Fin (N + 2) | y ∈ U' i} := fun r hyr ↦ by
        dsimp only [mem_ofPred_eq, W'] at hyr; by_cases hr : r < N + 1
        · rw [dite_eq_left hr] at hyr; exact ⟨⟨r, Nat.lt_succ_of_lt hr⟩, hyr, rfl⟩
        · rw [dite_eq_right hr] at hyr
          exact False.elim (hyB.1 (mem_iUnion₂.mpr ⟨r, Nat.not_lt.mp hr, hyr⟩))
      exact ((Set.ncard_le_ncard hsub (toFinite _)).trans
        (Set.ncard_image_le (toFinite _))).trans (hU'card y hyB)
    · dsimp only [W']; split_ifs with hr
      · exact (hU'out y hyB ⟨r, Nat.lt_succ_of_lt hr⟩).trans (by dsimp [U]; rw [ite_eq_left hr])
      · rw [hWeq r (by omega)]
  choose step hstep using hex_step
  let seq : ∀ N : ℕ, State N := Nat.rec ⟨H, hH_open, hH_cov, fun _ _ ↦ rfl⟩ step
  have hsub {N M : ℕ} (hNM : N ≤ M) (r : ℕ) : (seq M).val r ⊆ (seq N).val r := by
    induction hNM with | refl => exact Subset.rfl | @step M _ ih => exact ((hstep M _).1 r).trans ih
  have hstab {N M : ℕ} (hNM : N ≤ M) {y : X} (hy : y ∈ interior (A N)) (r : ℕ) :
      y ∈ (seq M).val r ↔ y ∈ (seq N).val r := by
    induction hNM with | refl => rfl | @step M hNM ih =>
      rw [(hstep M _).2.2 y (fun hBM ↦ hBM.2 (interior_mono (hA_mono hNM) hy)) r, ih]
  let V (r : ℕ) : Set X := ⋂ N : ℕ, (seq N).val r
  have hV_eq (r : ℕ) : V r = ⋃ N : ℕ, (seq N).val r ∩ interior (A N) := Set.ext fun x ↦
    ⟨fun hx ↦ let ⟨N, hxN⟩ := hA_int_cov x; mem_iUnion.mpr ⟨N, mem_iInter.mp hx N, hxN⟩,
     fun hx ↦ mem_iInter.mpr fun M ↦ let ⟨N, hxW, hxA⟩ := mem_iUnion.mp hx
      (le_total N M).elim (fun hNM ↦ (hstab hNM hxA r).mpr hxW) (fun hMN ↦ hsub hMN r hxW)⟩
  refine ⟨V, hLF.subset fun r ↦ iInter_subset _ 0,
    fun r ↦ hV_eq r ▸ isOpen_iUnion fun N ↦ ((seq N).property.1 r).inter isOpen_interior,
    fun r ↦ iInter_subset _ 0, eq_univ_of_forall fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨N, hxA⟩ := hA_int_cov x; obtain ⟨r, hxr⟩ :=
      mem_iUnion.mp ((seq N).property.2.1 ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨r, hV_eq r ▸ mem_iUnion.mpr ⟨N, hxr, hxA⟩⟩
  · have hexA : ∃ K : ℕ, x ∈ A K := let ⟨N, hxN⟩ := hA_int_cov x; ⟨N, interior_subset hxN⟩
    have hne0 : Nat.find hexA ≠ 0 := fun h0 ↦ let ⟨r, hxr⟩ := mem_iUnion.mp (hH_cov ▸ mem_univ x)
      (h0 ▸ Nat.find_spec hexA) (mem_iUnion₂.mpr ⟨r, Nat.zero_le r, hxr⟩)
    let N₀ := Nat.find hexA - 1; have hfind : Nat.find hexA = N₀ + 1 := by omega
    have hxB : x ∈ B N₀ := ⟨hfind ▸ Nat.find_spec hexA,
      fun hxint ↦ Nat.find_min hexA (by omega : N₀ < Nat.find hexA) (interior_subset hxint)⟩
    exact (Set.ncard_le_ncard (s := {r : ℕ | x ∈ V r}) (t := {r : ℕ | x ∈ (seq (N₀ + 1)).val r})
      (fun r hr ↦ mem_iInter.mp hr (N₀ + 1)) ((hLF.point_finite x).subset
        fun r (hr : x ∈ (seq (N₀ + 1)).val r) ↦ hsub (Nat.zero_le (N₀ + 1)) r hr)).trans
      ((hstep N₀ (seq N₀)).2.1 x hxB)

private lemma dyadicTernaryNode_mul_pow {r R M₁ M : ℕ} (q : ℕ) (hM : M₁ ≤ M) (hr : r ≤ R) :
    (((q : ℝ) * 3 ^ (r + 1) + 1) * 2 ^ (M - M₁) * 3 ^ (R - r)) =
      dyadicTernaryNode r M₁ q * (2 : ℝ) ^ M * (3 : ℝ) ^ (R + 1) := by
  rw [dyadicTernaryNode_def, show (2 : ℝ) ^ M = (2 : ℝ) ^ M₁ * (2 : ℝ) ^ (M - M₁) by
    rw [← pow_add, Nat.add_sub_of_le hM], show (3 : ℝ) ^ (R + 1) =
    (3 : ℝ) ^ (r + 1) * (3 : ℝ) ^ (R - r) by rw [← pow_add]; congr 1; omega]
  field_simp [show ((2 : ℝ) ^ M₁) ≠ 0 by positivity, show ((3 : ℝ) ^ (r + 1)) ≠ 0 by positivity]

/-- Arithmetic disjointness of dyadic-ternary division nodes across distinct $r_1 \neq r_2$. -/
theorem dyadicTernaryNode_ne_of_ne {r₁ r₂ : ℕ} (hr : r₁ ≠ r₂) (M₁ q₁ M₂ q₂ : ℕ) :
    dyadicTernaryNode r₁ M₁ q₁ ≠ dyadicTernaryNode r₂ M₂ q₂ := by
  wlog hlt : r₁ < r₂ generalizing r₁ r₂ M₁ q₁ M₂ q₂
  · exact (this hr.symm M₂ q₂ M₁ q₁ (lt_of_le_of_ne (not_lt.mp hlt) hr.symm)).symm
  intro heq; let M := max M₁ M₂
  have h1 := dyadicTernaryNode_mul_pow q₁ (le_max_left M₁ M₂) hlt.le
  have h2 := dyadicTernaryNode_mul_pow q₂ (le_max_right M₁ M₂) (le_refl r₂)
  rw [Nat.sub_self, pow_zero, mul_one] at h2
  have hnat : (q₁ * 3 ^ (r₁ + 1) + 1) * 2 ^ (M - M₁) * 3 ^ (r₂ - r₁) =
      (q₂ * 3 ^ (r₂ + 1) + 1) * 2 ^ (M - M₂) := by exact_mod_cast (heq ▸ h1).trans h2.symm
  have hdvd3 : 3 ∣ (q₁ * 3 ^ (r₁ + 1) + 1) * 2 ^ (M - M₁) * 3 ^ (r₂ - r₁) :=
    dvd_mul_of_dvd_right (by rw [show r₂ - r₁ = (r₂ - r₁ - 1) + 1 by omega, pow_succ]; simp) _
  rw [hnat] at hdvd3
  rcases Nat.Prime.dvd_mul Nat.prime_three |>.mp hdvd3 with ⟨c, hc⟩ | h2dvd
  · rw [pow_succ, ← mul_assoc] at hc; have hmod := congrArg (· % 3) hc; omega
  · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h2dvd; omega

/-- The closed unit bricks $(B_{r, M, q})_{q \le 2^M}$ cover $[0, 1]$. -/
theorem biUnion_closedUnitBrick_eq_Icc (r M : ℕ) :
    (⋃ q ≤ 2 ^ M, closedUnitBrick r M q) = Icc 0 1 := by
  classical
  refine Subset.antisymm (iUnion₂_subset fun _ _ ↦ inter_subset_left) fun t ht ↦ ?_
  have hex : ∃ q : ℕ, q ≤ 2 ^ M ∧ t ≤ unitBrickRight r M q := ⟨2 ^ M, le_rfl, by simpa using ht.2⟩
  refine mem_iUnion₂.mpr ⟨Nat.find hex, (Nat.find_spec hex).1, ht, ?_, (Nat.find_spec hex).2⟩
  rcases hq : Nat.find hex with _ | k
  · simp [ht.1]
  · have hspec := (Nat.find_spec hex).1; rw [hq] at hspec; have hkM := Nat.lt_of_succ_le hspec
    rw [unitBrickLeft_succ, ← unitBrickRight_of_ne r M hkM.ne]
    exact le_of_not_ge fun hle ↦ Nat.find_min hex (by rw [hq]; exact k.lt_succ_self) ⟨hkM.le, hle⟩

/-- For $q \le 2^M$, $B_{r, M, q}$ lies in $\{t \in [0, 1] \mid |t - q / 2^M| < 2 / 2^M\}$. -/
theorem closedUnitBrick_subset_abs_sub_lt {r M q : ℕ} (hq : q ≤ 2 ^ M) :
    closedUnitBrick r M q ⊆
      {t ∈ Icc (0 : ℝ) 1 | |t - (q : ℝ) / (2 : ℝ) ^ M| < 2 * ((2 : ℝ) ^ M)⁻¹} := by
  intro t ht; obtain ⟨ht01, htl, htr⟩ := mem_closedUnitBrick_iff.mp ht
  have hinv_pos : (0 : ℝ) < ((2 : ℝ) ^ M)⁻¹ := by positivity
  refine ⟨ht01, abs_lt.mpr ⟨?_, ?_⟩⟩
  · rcases eq_or_ne q 0 with rfl | hq0
    · simp only [Nat.cast_zero, zero_div, sub_zero]; linarith [ht01.1]
    · rw [unitBrickLeft_def, ite_eq_right hq0] at htl
      have hl := (dyadicTernaryNode_bounds r M (q - 1)).1.trans_le htl
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hq0), Nat.cast_one, sub_div, one_div] at hl
      linarith
  · by_cases hqM : q = 2 ^ M
    · subst hqM
      rw [show ((2 ^ M : ℕ) : ℝ) / (2 : ℝ) ^ M = 1 by push_cast; exact div_self (by positivity)]
      linarith [ht01.2]
    · have hr := (unitBrickRight_of_ne r M hqM ▸ htr).trans_lt (dyadicTernaryNode_bounds r M q).2
      rw [add_div, one_div] at hr; linarith

private lemma closedUnitBrick_overlap {r M q₁ q₂ : ℕ} (hq₂ : q₂ ≤ 2 ^ M) (hlt : q₁ < q₂) {t : ℝ}
    (ht₁ : t ∈ closedUnitBrick r M q₁) (ht₂ : t ∈ closedUnitBrick r M q₂) :
    q₂ = q₁ + 1 ∧ t = dyadicTernaryNode r M q₁ := by
  have hr₁ : t ≤ dyadicTernaryNode r M q₁ := by
    simpa [unitBrickRight_of_ne r M (hlt.trans_le hq₂).ne] using ht₁.2.2
  have hl₂ : dyadicTernaryNode r M (q₂ - 1) ≤ t := by
    have h2 := ht₂.2.1; rwa [unitBrickLeft_def, ite_eq_right (by omega : q₂ ≠ 0)] at h2
  have hle_q : q₂ - 1 ≤ q₁ := by
    by_contra! hgt; exact not_lt_of_ge (hl₂.trans hr₁) (dyadicTernaryNode_strictMono r M hgt)
  exact ⟨by omega, le_antisymm hr₁ (by simpa [show q₂ = q₁ + 1 by omega] using hl₂)⟩

/-- At every $t \in \mathbb{R}$, at most two bricks $B_{r, M, q}$ ($q \le 2^M$) contain $t$. -/
theorem ncard_closedUnitBrick_le_two (r M : ℕ) (t : ℝ) :
    {q : Fin (2 ^ M + 1) | t ∈ closedUnitBrick r M q.val}.ncard ≤ 2 := by
  classical
  let B : Finset (Fin (2 ^ M + 1)) := Finset.univ.filter fun q ↦ t ∈ closedUnitBrick r M q.val
  rw [Set.ncard_eq_toFinset_card',
    show {q | t ∈ closedUnitBrick r M q.val}.toFinset = B by ext; simp [B]]
  by_cases hne : B.Nonempty
  · let q₀ := B.min' hne
    have hq₀ : t ∈ closedUnitBrick r M q₀.val := (Finset.mem_filter.mp (B.min'_mem hne)).2
    rw [← Finset.card_image_of_injOn (f := Fin.val) (fun _ _ _ _ h ↦ Fin.ext h)]
    refine (Finset.card_le_card (t := {q₀.val, q₀.val + 1}) fun m hm ↦ ?_).trans Finset.card_le_two
    obtain ⟨q, hqB, rfl⟩ := Finset.mem_image.mp hm
    rcases lt_or_eq_of_le (Fin.val_le_of_le (B.min'_le q hqB)) with hlt | heq'
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
        (closedUnitBrick_overlap q.is_le hlt hq₀ (Finset.mem_filter.mp hqB).2).1)
    · exact Finset.mem_insert.mpr (Or.inl heq'.symm)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Equality $|\{q \le 2^M \mid t \in B_{r, M, q}\}| = 2$ forces $t = \xi(r, M, p)$. -/
theorem exists_eq_dyadicTernaryNode_of_ncard_closedUnitBrick_eq_two {r M : ℕ} {t : ℝ}
    (h : {q : Fin (2 ^ M + 1) | t ∈ closedUnitBrick r M q.val}.ncard = 2) :
    ∃ p : ℕ, t = dyadicTernaryNode r M p := by
  obtain ⟨q₁, q₂, hq₁, hq₂, hne⟩ := (Set.one_lt_ncard_iff (toFinite _)).mp (by rw [h]; decide)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt'
  · exact ⟨q₁.val, (closedUnitBrick_overlap q₂.is_le hlt hq₁ hq₂).2⟩
  · exact ⟨q₂.val, (closedUnitBrick_overlap q₁.is_le hgt' hq₂ hq₁).2⟩
end DyadicTernaryBricksAndShrinking

section ParacompactIntervalProducts
private lemma hasCoveringDimLE_prod_unitInterval {X : Type*} [TopologicalSpace X]
    [ParacompactSpace X] [R1Space X] {n : ℕ} (hX : HasCoveringDimLE X n) :
    HasCoveringDimLE (X × Icc (0 : ℝ) 1) (n + 1) := by
  rcases isEmpty_or_nonempty X with _ | hneX
  · exact hasCoveringDimLT_of_isEmpty _ _
  refine hasCoveringDimLT_iff.mpr fun k U hUo hUcov ↦ ?_
  let I01 := Icc (0 : ℝ) 1; let J := Σ M : ℕ, Fin (2 ^ M + 1) → Fin k
  have _ : Nonempty J := let ⟨x₀⟩ := hneX; ⟨⟨0, fun _ ↦
    (mem_iUnion.mp (hUcov ▸ mem_univ (x₀, (⟨0, le_rfl, zero_le_one⟩ : I01)))).choose⟩⟩
  let T (M : ℕ) (q : Fin (2 ^ M + 1)) : Set I01 :=
    {t : I01 | |t.val - (q.val : ℝ) / (2 : ℝ) ^ M| < 2 * ((2 : ℝ) ^ M)⁻¹}
  let G (p : J) : Set X :=
    ⋃ (O : Set X) (_ : IsOpen O ∧ ∀ q : Fin (2 ^ p.1 + 1), O ×ˢ T p.1 q ⊆ U (p.2 q)), O
  have hGo (p : J) : IsOpen (G p) := isOpen_iUnion fun _ ↦ isOpen_iUnion fun hO ↦ hO.1
  have hGT_sub (p : J) (q : Fin (2 ^ p.1 + 1)) : G p ×ˢ T p.1 q ⊆ U (p.2 q) :=
    fun ⟨_, _⟩ ⟨hxG, htT⟩ ↦ let ⟨_, hO, hxO⟩ := mem_iUnion₂.mp hxG; hO.2 q ⟨hxO, htT⟩
  have hGcov : (⋃ p : J, G p) = univ := eq_univ_of_forall fun x₀ ↦ by
    choose j_of Ox Wt hOx hWt hx₀Ox htWt hOWU using fun t : I01 ↦
      let ⟨j, hxt⟩ := mem_iUnion.mp (hUcov ▸ mem_univ (x₀, t))
      let ⟨Ox, Wt, hOx, hWt, hx₀, ht, hsub⟩ := isOpen_prod_iff.mp (hUo j) x₀ t hxt
      (⟨j, Ox, Wt, hOx, hWt, hx₀, ht, hsub⟩ : ∃ (j : Fin k) (Ox : Set X) (Wt : Set I01),
        IsOpen Ox ∧ IsOpen Wt ∧ x₀ ∈ Ox ∧ t ∈ Wt ∧ Ox ×ˢ Wt ⊆ U j)
    obtain ⟨F, hFcov⟩ :=
      isCompact_univ.elim_finite_subcover Wt hWt fun t _ ↦ mem_iUnion.mpr ⟨t, htWt t⟩
    obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
      (c := fun s : F ↦ Wt s.val) (fun s ↦ hWt s.val)
      (fun t ht ↦ let ⟨y, hyF, hty⟩ := mem_iUnion₂.mp (hFcov ht); mem_iUnion.mpr ⟨⟨y, hyF⟩, hty⟩)
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / δ)
    have hmesh : 2 * ((2 : ℝ) ^ M)⁻¹ < δ := by
      rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hδ_pos).mp
        (hM.trans (show (M : ℝ) < (2 : ℝ) ^ M by exact_mod_cast Nat.lt_two_pow_self))]
    have hyq_mem (q : Fin (2 ^ M + 1)) : (q.val : ℝ) / (2 : ℝ) ^ M ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) (by positivity),
        (div_le_one (by positivity)).mpr (by exact_mod_cast q.is_le)⟩
    choose s_of hs_ball using
      fun q : Fin (2 ^ M + 1) ↦ hleb ⟨(q.val : ℝ) / (2 : ℝ) ^ M, hyq_mem q⟩ (mem_univ _)
    refine mem_iUnion.mpr ⟨⟨M, fun q ↦ j_of (s_of q).val⟩, mem_iUnion₂.mpr
      ⟨⋂ s ∈ F, Ox s, ⟨isOpen_biInter_finset fun s _ ↦ hOx s, fun q ⟨x, t⟩ ⟨hxO, htT⟩ ↦ ?_⟩,
        mem_iInter₂.mpr fun s _ ↦ hx₀Ox s⟩⟩
    exact hOWU (s_of q).val ⟨mem_iInter₂.mp hxO (s_of q).val (s_of q).property, hs_ball q
      (Metric.mem_ball.mpr ((show dist t _ < 2 * ((2 : ℝ) ^ M)⁻¹ from htT).trans hmesh))⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat J
  obtain ⟨H, hHo, hHcov, hH_lf, hHG⟩ := precise_refinement (fun r : ℕ ↦ G (g r)) (fun r ↦ hGo _)
    (eq_univ_of_forall fun x ↦ let ⟨p, hx⟩ := mem_iUnion.mp (hGcov ▸ mem_univ x)
      let ⟨r, hr⟩ := hg p; mem_iUnion.mpr ⟨r, hr ▸ hx⟩)
  obtain ⟨W, hW_lf, hWo, hWH, hWcov, hWcard⟩ :=
    hH_lf.exists_open_shrinking_of_hasCoveringDimLT hHo hHcov hX
  obtain ⟨W', -, -, hW'cov, -, hW'cl⟩ :=
    exists_pointFinite_open_closure_subset hWo hW_lf.pointFinite hWcov
  let E (r : ℕ) : Set X := closure (W' r); have hE_lf : LocallyFinite E := hW_lf.subset hW'cl
  have hEcov : (⋃ r, E r) = univ := eq_univ_of_forall fun x ↦
    let ⟨r, hxr⟩ := mem_iUnion.mp (hW'cov ▸ mem_univ x); mem_iUnion.mpr ⟨r, subset_closure hxr⟩
  have hEcard (x : X) : {r : ℕ | x ∈ E r}.ncard ≤ n + 1 := (Set.ncard_le_ncard
    (t := {r : ℕ | x ∈ W r}) (fun r hr ↦ hW'cl r hr) (hW_lf.point_finite x)).trans (hWcard x)
  let P (p : Σ r : ℕ, Fin (2 ^ (g r).1 + 1)) : Set (X × I01) :=
    E p.1 ×ˢ ((Subtype.val : I01 → ℝ) ⁻¹' closedUnitBrick p.1 (g p.1).1 p.2.val)
  have hP_closed (p : Σ r : ℕ, Fin (2 ^ (g r).1 + 1)) : IsClosed (P p) :=
    isClosed_closure.prod ((isClosed_closedUnitBrick _ _ _).preimage continuous_subtypeVal)
  have hP_lf : LocallyFinite P := fun ⟨x, _⟩ ↦ let ⟨Ox, hOx_nhds, hOx_fin⟩ := hE_lf x
    ⟨Ox ×ˢ univ, prod_mem_nhds hOx_nhds univ_mem,
      (hOx_fin.biUnion fun r _ ↦ finite_range (Sigma.mk r)).subset fun ⟨r, q⟩
        ⟨⟨x', _⟩, ⟨hx'E, _⟩, hx'Ox, _⟩ ↦ mem_iUnion₂.mpr ⟨r, ⟨x', hx'E, hx'Ox⟩, mem_range_self q⟩⟩
  let C (j : Fin k) : Set (X × I01) :=
    ⋃ p : Σ r : ℕ, Fin (2 ^ (g r).1 + 1), if (g p.1).2 p.2 = j then P p else ∅
  have hC_closed (j : Fin k) : IsClosed (C j) :=
    (hP_lf.subset fun p ↦ by split_ifs <;> [exact Subset.rfl; exact empty_subset _]).isClosed_iUnion
      fun p ↦ by split_ifs <;> [exact hP_closed p; exact isClosed_empty]
  have hCU (j : Fin k) : C j ⊆ U j := fun _ hxC ↦ by
    obtain ⟨⟨r, q⟩, hzq⟩ := mem_iUnion.mp hxC; dsimp only at hzq
    split_ifs at hzq with hqj <;> [skip; exact False.elim hzq]
    exact hqj ▸ hGT_sub (g r) q ⟨hHG r (hWH r (hW'cl r hzq.1)),
      (closedUnitBrick_subset_abs_sub_lt q.is_le hzq.2).2⟩
  have hCcov : (⋃ j, C j) = univ := eq_univ_of_forall fun ⟨x, t⟩ ↦ by
    obtain ⟨r, hxE⟩ := mem_iUnion.mp (hEcov ▸ mem_univ x)
    obtain ⟨q₀, hq₀, htB⟩ :=
      mem_iUnion₂.mp (by rw [biUnion_closedUnitBrick_eq_Icc r (g r).1]; exact t.property)
    exact mem_iUnion.mpr ⟨(g r).2 ⟨q₀, Nat.lt_succ_of_le hq₀⟩,
      mem_iUnion.mpr ⟨⟨r, ⟨q₀, Nat.lt_succ_of_le hq₀⟩⟩, by rw [ite_eq_left rfl]; exact ⟨hxE, htB⟩⟩⟩
  have hCcard : ∀ z : X × I01, {j : Fin k | z ∈ C j}.ncard ≤ n + 2 := fun ⟨x, t⟩ ↦ by
    classical
    let A : Finset ℕ := (hE_lf.point_finite x).toFinset
    have hA_card : A.card ≤ n + 1 :=
      (Set.ncard_eq_toFinset_card _ (hE_lf.point_finite x)).symm.trans_le (hEcard x)
    let B_fin (r : ℕ) :=
        {q : Fin (2 ^ (g r).1 + 1) | t.val ∈ closedUnitBrick r (g r).1 q.val}.toFinset
    have hB_eq (r : ℕ) : (B_fin r).card =
        {q : Fin (2 ^ (g r).1 + 1) | t.val ∈ closedUnitBrick r (g r).1 q.val}.ncard :=
      (Set.ncard_eq_toFinset_card' _).symm
    have hB_uniq {r₁ r₂ : ℕ} (h1 : 2 ≤ (B_fin r₁).card) (h2 : 2 ≤ (B_fin r₂).card) : r₁ = r₂ := by
      by_contra hne
      obtain ⟨p₁, hp₁⟩ := exists_eq_dyadicTernaryNode_of_ncard_closedUnitBrick_eq_two
        (le_antisymm (ncard_closedUnitBrick_le_two r₁ _ _) (h1.trans_eq (hB_eq r₁)))
      obtain ⟨p₂, hp₂⟩ := exists_eq_dyadicTernaryNode_of_ncard_closedUnitBrick_eq_two
        (le_antisymm (ncard_closedUnitBrick_le_two r₂ _ _) (h2.trans_eq (hB_eq r₂)))
      exact dyadicTernaryNode_ne_of_ne hne (g r₁).1 p₁ (g r₂).1 p₂ (hp₁.symm.trans hp₂)
    have hsigma_card : (A.sigma B_fin).card ≤ n + 2 := by
      rw [Finset.card_sigma]
      by_cases hex : ∃ r₀ ∈ A, 2 ≤ (B_fin r₀).card
      · obtain ⟨r₀, hr₀A, hr₀2⟩ := hex; rw [← Finset.add_sum_erase A _ hr₀A]
        have her : ∑ r ∈ A.erase r₀, (B_fin r).card ≤ (A.erase r₀).card :=
          (Finset.sum_le_sum (s := A.erase r₀) (g := fun _ ↦ 1) fun r hr ↦
            Nat.le_of_not_lt fun hgt ↦ (Finset.ne_of_mem_erase hr) (hB_uniq hgt hr₀2)).trans_eq
            (by simp)
        have := Finset.card_erase_add_one hr₀A
        have := (hB_eq r₀).trans_le (ncard_closedUnitBrick_le_two r₀ _ _); omega
      · push Not at hex; have : ∑ r ∈ A, (B_fin r).card ≤ A.card := by
          simpa using Finset.sum_le_sum fun r hr ↦ Nat.lt_succ_iff.mp (hex r hr)
        omega
    let img : Finset (Fin k) := (A.sigma B_fin).image fun p ↦ (g p.1).2 p.2
    have hsub_img : {j : Fin k | (x, t) ∈ C j} ⊆ (img : Set (Fin k)) := fun j hj ↦ by
      obtain ⟨⟨r, q⟩, hzq⟩ := mem_iUnion.mp hj; dsimp only at hzq
      split_ifs at hzq with hqj <;> [skip; exact False.elim hzq]
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨r, q⟩, Finset.mem_sigma.mpr
        ⟨(hE_lf.point_finite x).mem_toFinset.mpr hzq.1, Set.mem_toFinset.mpr hzq.2⟩, hqj⟩)
    exact (Set.ncard_le_ncard hsub_img img.finite_toSet).trans
      ((Set.ncard_coe_finset img).trans_le (Finset.card_image_le.trans hsigma_card))
  obtain ⟨V, hVo, hCV, hVcl, -, hVcard⟩ := exists_open_swelling_of_isClosed hC_closed hUo hCU hCcard
  exact ⟨V, hVo, fun j ↦ subset_closure.trans (hVcl j), eq_univ_of_forall fun z ↦
    let ⟨j, hzj⟩ := mem_iUnion.mp (hCcov ▸ mem_univ z); mem_iUnion.mpr ⟨j, hCV j hzj⟩, hVcard⟩

private noncomputable def iooHomeomorphReal {a b : ℝ} (hab : a < b) : Ioo a b ≃ₜ ℝ :=
  have hba : 0 < b - a := sub_pos.mpr hab
  ((orderIsoIooNegOneOne ℝ).toHomeomorph.trans ({
    toFun := fun x ↦ ⟨(b - a) / 2 * x.val + (a +
        b) / 2, by nlinarith [x.property.1], by nlinarith [x.property.2]⟩
    invFun := fun y ↦ ⟨(2 * y.val - (a + b)) / (b - a),
      (lt_div_iff₀ hba).mpr (by linarith [y.property.1]), (div_lt_iff₀ hba).mpr
          (by linarith [y.property.2])⟩
    left_inv := fun x ↦ Subtype.ext (by field_simp [hba.ne']; ring)
    right_inv := fun y ↦ Subtype.ext (by field_simp [hba.ne']; ring)
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop } : Ioo (-1 : ℝ) 1 ≃ₜ Ioo a b)).symm

private lemma coveringDim_prod_le_succ_of_forall {X J : Type*} [TopologicalSpace X]
    [TopologicalSpace J] (h : ∀ {n : ℕ}, HasCoveringDimLE X n → HasCoveringDimLE (X × J) (n + 1)) :
    coveringDim (X × J) ≤ coveringDim X + 1 := by
  rcases hd : coveringDim X with _ | _ | n
  · have : IsEmpty X := coveringDim_eq_bot_iff.mp hd; simp
  · exact le_top
  · exact_mod_cast coveringDim_le_iff.mpr (h (coveringDim_le_iff.mp hd.le))
section ParacompactR1
variable {X : Type*} [TopologicalSpace X] [ParacompactSpace X] [R1Space X]
/-- **Paracompact closed-interval product theorem** on paracompact $R_1$ spaces. -/
theorem HasCoveringDimLE.prod_Icc_of_paracompact {n : ℕ} (hX : HasCoveringDimLE X n) (a b : ℝ) :
    HasCoveringDimLE (X × Icc a b) (n + 1) := by
  rcases lt_trichotomy a b with hab | rfl | hgt
  · exact (((Homeomorph.refl X).prodCongr (iccHomeoI a b hab)).hasCoveringDimLE (n + 1)).mpr
      (hasCoveringDimLE_prod_unitInterval hX)
  · let _ : Unique (Icc a a) :=
      ⟨⟨⟨a, le_rfl, le_rfl⟩⟩, fun t ↦ Subtype.ext (le_antisymm t.property.2 t.property.1)⟩
    exact ((Homeomorph.prodUnique X (Icc a a)).hasCoveringDimLE (n + 1)).mpr
      (hX.mono (Nat.le_succ n))
  · have : IsEmpty (Icc a b) := ⟨fun t ↦ not_lt_of_ge (t.property.1.trans t.property.2) hgt⟩
    exact hasCoveringDimLT_of_isEmpty _ _

/-- **Paracompact real-line product theorem** on paracompact $R_1$ spaces. -/
theorem HasCoveringDimLE.prod_real_of_paracompact {n : ℕ} (hX : HasCoveringDimLE X n) :
    HasCoveringDimLE (X × ℝ) (n + 1) := by
  have hLF : LocallyFinite fun z : ℤ ↦ (univ ×ˢ Icc (z : ℝ) ((z : ℝ) + 1) : Set (X × ℝ)) :=
    fun ⟨_, t⟩ ↦ ⟨univ ×ˢ Ioo (t - 1) (t + 1),
      prod_mem_nhds univ_mem (Ioo_mem_nhds (by linarith) (by linarith)),
      (Set.finite_Icc (⌊t⌋ - 2) (⌈t⌉ + 1)).subset fun z ⟨⟨_, s⟩, ⟨_, hsI⟩, _, hsO⟩ ↦
        ⟨Int.le_of_lt (by exact_mod_cast (by linarith [Int.floor_le t, hsI.2, hsO.1] :
            (⌊t⌋ : ℝ) - 2 < z)),
         Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith [Int.le_ceil t, hsI.1, hsO.2] :
            (z : ℝ) < (⌈t⌉ : ℝ) + 1 + 1))⟩⟩
  refine hLF.hasCoveringDimLE_of_isClosed_cover (fun _ ↦ isClosed_univ.prod isClosed_Icc)
    (eq_univ_of_forall fun ⟨_, t⟩ ↦
      mem_iUnion.mpr ⟨⌊t⌋, trivial, Int.floor_le t, (Int.lt_floor_add_one t).le⟩)
    fun z ↦ (((Homeomorph.Set.prod univ _).trans
      ((Homeomorph.Set.univ X).prodCongr (Homeomorph.refl _))).hasCoveringDimLE (n + 1)).mpr
      (hX.prod_Icc_of_paracompact (z : ℝ) ((z : ℝ) + 1))

/-- **Paracompact open-interval product theorem** on paracompact $R_1$ spaces. -/
theorem HasCoveringDimLE.prod_Ioo_of_paracompact {n : ℕ} (hX : HasCoveringDimLE X n) (a b : ℝ) :
    HasCoveringDimLE (X × Ioo a b) (n + 1) := by
  rcases lt_or_ge a b with hab | hba
  · exact (((Homeomorph.refl X).prodCongr (iooHomeomorphReal hab)).hasCoveringDimLE (n + 1)).mpr
      hX.prod_real_of_paracompact
  · have : IsEmpty (Ioo a b) := ⟨fun t ↦ not_lt_of_ge hba (t.property.1.trans t.property.2)⟩
    exact hasCoveringDimLT_of_isEmpty _ _
variable (X)
/-- Closed-interval bound $\dim(X \times [a, b]) \le \dim X + 1$ on paracompact $R_1$ $X$. -/
theorem coveringDim_prod_Icc_le (a b : ℝ) : coveringDim (X × Icc a b) ≤ coveringDim X + 1 :=
  coveringDim_prod_le_succ_of_forall fun hX ↦ hX.prod_Icc_of_paracompact a b

/-- Real-line product bound $\dim(X \times \mathbb{R}) \le \dim X + 1$ on paracompact $R_1$ $X$. -/
theorem coveringDim_prod_real_le : coveringDim (X × ℝ) ≤ coveringDim X + 1 :=
  coveringDim_prod_le_succ_of_forall fun hX ↦ hX.prod_real_of_paracompact

/-- Open-interval product bound $\dim(X \times (a, b)) \le \dim X + 1$ on paracompact $R_1$ $X$. -/
theorem coveringDim_prod_Ioo_le (a b : ℝ) : coveringDim (X × Ioo a b) ≤ coveringDim X + 1 :=
  coveringDim_prod_le_succ_of_forall fun hX ↦ hX.prod_Ioo_of_paracompact a b
end ParacompactR1
end ParacompactIntervalProducts

section ExactDimensionsOfRealAndIntervals
/-- The real line satisfies `HasLargeInductiveDimensionLE ℝ 1`. -/
theorem hasLargeInductiveDimensionLE_real_one : HasLargeInductiveDimensionLE ℝ 1 := by
  refine hasLargeInductiveDimensionLT_succ_iff.mpr fun A B hA hB hAB ↦ ?_
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨∅, isOpen_empty, Subset.rfl, by simp, by rw [frontier_empty]; infer_instance⟩
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · exact ⟨univ, isOpen_univ, subset_univ A, by simp, by rw [frontier_univ]; infer_instance⟩
  let U : Set ℝ := {x : ℝ | Metric.infDist x A < Metric.infDist x B}
  have hUo : IsOpen U := isOpen_lt (Metric.continuous_infDist_pt A) (Metric.continuous_infDist_pt B)
  have hAU : A ⊆ U := fun x hxA ↦ (Metric.infDist_zero_of_mem hxA).trans_lt
    ((hB.notMem_iff_infDist_pos hBne).mp (Set.disjoint_left.mp hAB hxA))
  have hcl_le : closure U ⊆ {x : ℝ | Metric.infDist x A ≤ Metric.infDist x B} :=
    closure_minimal (fun _ (hx : Metric.infDist _ A < _) ↦ hx.le)
      (isClosed_le (Metric.continuous_infDist_pt A) (Metric.continuous_infDist_pt B))
  have hclB : Disjoint (closure U) B := Set.disjoint_left.mpr fun x hxcl hxB ↦
    not_lt_of_ge ((hcl_le hxcl).trans_eq (Metric.infDist_zero_of_mem hxB))
      ((hA.notMem_iff_infDist_pos hAne).mp (Set.disjoint_right.mp hAB hxB))
  refine ⟨U, hUo, hAU, hclB, ?_⟩
  have hfrE {x : ℝ} (hx : x ∈ frontier U) : Metric.infDist x A = Metric.infDist x B :=
    let hx' := hUo.frontier_eq ▸ hx; le_antisymm (hcl_le hx'.1) (not_lt.mp hx'.2)
  have hnot_sub {u v : ℝ} (huv : u < v) : ¬ (Ioo u v ⊆ frontier U) := fun hsub ↦ by
    let m := (u + v) / 2; set d := Metric.infDist m B
    have hm : m ∈ Ioo u v := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hmE : Metric.infDist m A = d := hfrE (hsub hm)
    have hd_pos : 0 < d := (hB.notMem_iff_infDist_pos hBne).mp fun hmB ↦ Set.disjoint_right.mp
      hAB hmB ((hA.mem_iff_infDist_zero hAne).mpr (hmE.trans (Metric.infDist_zero_of_mem hmB)))
    obtain ⟨b, hbB, hmb⟩ := hB.exists_infDist_eq_dist hBne m
    rw [Real.dist_eq] at hmb; change d = |m - b| at hmb
    let δ := min ((v - u) / 4) (d / 2); have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ_u : δ ≤ (v - u) / 4 := min_le_left _ _; have hδ_d : δ ≤ d / 2 := min_le_right _ _
    let y := if m ≤ b then m + δ else m - δ
    have hy : y ∈ Ioo u v := by dsimp [y, m]; split_ifs <;> constructor <;> linarith
    obtain ⟨a, haA, hya⟩ := hA.exists_infDist_eq_dist hAne y
    have hyB : |y - a| ≤ |y - b| := Real.dist_eq y a ▸ Real.dist_eq y b ▸
      hya.symm.trans_le ((hfrE (hsub hy)).trans_le (Metric.infDist_le_dist_of_mem hbB))
    have hmA : d ≤ |m - a| :=
      Real.dist_eq m a ▸ hmE.symm.trans_le (Metric.infDist_le_dist_of_mem haA)
    have hab : a = b := by
      rcases le_or_gt m b with hle | hgt
      · rw [abs_of_nonpos (by linarith)] at hmb
        rw [show |y - b| = d - δ by
          rw [show y = m + δ from ite_eq_left hle, abs_of_nonpos (by linarith)]; linarith,
          show y = m + δ from ite_eq_left hle, abs_le] at hyB
        rw [abs_of_neg (by by_contra! h; rw [abs_of_nonneg h] at hmA; linarith)] at hmA; linarith
      · rw [abs_of_pos (by linarith)] at hmb
        rw [show |y - b| = d - δ by
          rw [show y = m - δ from ite_eq_right hgt.not_ge, abs_of_nonneg (by linarith)]; linarith,
          show y = m - δ from ite_eq_right hgt.not_ge, abs_le] at hyB
        rw [abs_of_pos (by by_contra! h; rw [abs_of_nonpos h] at hmA; linarith)] at hmA; linarith
    exact Set.disjoint_left.mp hAB haA (hab ▸ hbB)
  have hzdim : ZeroDimensionalSpace (frontier U) := by
    rw [Metric.zeroDimensionalSpace_iff_forall_pos_exists_isClopen_dist_le]; intro z ε hε
    obtain ⟨p, hpI, hpnot⟩ := Set.not_subset.mp (hnot_sub (by linarith : z.val - ε / 2 < z.val))
    obtain ⟨q, hqI, hqnot⟩ := Set.not_subset.mp (hnot_sub (by linarith : z.val < z.val + ε / 2))
    have hueq : (Subtype.val : frontier U → ℝ) ⁻¹' Ioo p q = Subtype.val ⁻¹' Icc p q :=
      Set.ext fun w ↦ ⟨fun hw ↦ ⟨hw.1.le, hw.2.le⟩, fun hw ↦
        ⟨lt_of_le_of_ne hw.1 fun h ↦ hpnot (h ▸ w.property), lt_of_le_of_ne hw.2 fun h ↦ hqnot
            (h ▸ w.property)⟩⟩
    refine ⟨Subtype.val ⁻¹' Ioo p q, ⟨hueq ▸ isClosed_Icc.preimage continuous_subtypeVal,
      isOpen_Ioo.preimage continuous_subtypeVal⟩, ⟨hpI.2, hqI.1⟩, fun x hx y hy ↦ ?_⟩
    exact abs_le.mpr ⟨by linarith [hx.1, hy.2, hpI.1, hqI.2],
      by linarith [hx.2, hy.1, hpI.1, hqI.2]⟩
  exact largeInductiveDimension_le_iff.mp
    (largeInductiveDimension_le_zero_iff_zeroDimensionalSpace.mpr hzdim)

/-- The real line satisfies `HasSmallInductiveDimensionLE ℝ 1`. -/
theorem hasSmallInductiveDimensionLE_real_one : HasSmallInductiveDimensionLE ℝ 1 :=
  hasLargeInductiveDimensionLE_real_one.hasSmallInductiveDimensionLE

/-- Exact Lebesgue covering dimension of $\mathbb{R}$: $\dim \mathbb{R} = 1$. -/
@[simp, grind =] theorem coveringDim_real : coveringDim ℝ = 1 := by
  simpa using (Homeomorph.funUnique (Fin 1) ℝ).symm.coveringDim_congr.trans (coveringDim_pi_real 1)

/-- Exact local covering dimension of $\mathbb{R}$: $\mathrm{locdim}\,\mathbb{R} = 1$. -/
@[simp, grind =] theorem localCoveringDim_real : localCoveringDim ℝ = 1 :=
  (localCoveringDim_eq_coveringDim_of_paracompact ℝ).trans coveringDim_real

/-- Exact small inductive dimension of $\mathbb{R}$: $\mathrm{ind}(\mathbb{R}) = 1$. -/
@[simp, grind =] theorem smallInductiveDimension_real : smallInductiveDimension ℝ = 1 :=
  smallInductiveDimension_eq 1 hasSmallInductiveDimensionLE_real_one
    (zeroDimensionalSpace_def'.not.mp not_zeroDimensionalSpace_real)

/-- Exact large inductive dimension of $\mathbb{R}$: $\mathrm{Ind}(\mathbb{R}) = 1$. -/
@[simp, grind =] theorem largeInductiveDimension_real : largeInductiveDimension ℝ = 1 :=
  largeInductiveDimension_eq 1 hasLargeInductiveDimensionLE_real_one
    not_hasLargeInductiveDimensionLE_real_zero

/-- For $a < b$ in $\mathbb{R}$, the open interval $(a, b)$ has covering dimension $1$. -/
theorem coveringDim_Ioo_of_lt {a b : ℝ} (hab : a < b) : coveringDim (Ioo a b) = 1 :=
  (iooHomeomorphReal hab).coveringDim_congr.trans coveringDim_real

/-- For $a < b$ in $\mathbb{R}$, the closed interval $[a, b]$ has covering dimension $1$. -/
theorem coveringDim_Icc_of_lt {a b : ℝ} (hab : a < b) : coveringDim (Icc a b) = 1 :=
  le_antisymm (isClosed_Icc.coveringDim_le.trans_eq coveringDim_real) ((coveringDim_Ioo_of_lt
    hab).symm.trans_le (IsEmbedding.inclusion Ioo_subset_Icc_self).coveringDim_le)
end ExactDimensionsOfRealAndIntervals
