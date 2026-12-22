module

public import PaperLib.NumberTheory.MultipleZeta.Basic

import PaperLib.NumberTheory.MultipleZeta.EulerSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Bradley--Zhao and Schlesinger--Zudilin $q$-Multiple Zeta Values and Duality Indices

This module develops two canonical real $q$-analogues of multiple zeta values together with the
combinatorial index-duality involutions of Zagier and Zhao:

1. **Admissibility and duality indices**:
   - `MultipleZeta.IsAdmissible`: admissibility for classical MZVs and Bradley--Zhao $q$MZVs
     ($k_i \ge 1$ for all $i$, and $k_1 \ge 2$ when nonempty).
   - `MultipleZeta.IsSZAdmissible`: admissibility for Schlesinger--Zudilin $q$MZVs
     ($k_1 \ge 1$ when nonempty, allowing $k_i = 0$ for $i \ge 2$).
   - `MultipleZeta.szDual` ($\mathbf{k}^\dagger$) and `MultipleZeta.mzvDual` ($\mathbf{k}^\vee$):
     the SZ-dual and MZV-dual indices, block decompositions, anti-homomorphism under concatenation,
     involutivity, weight preservation $\mathrm{wt}(\mathbf{k}^\vee) = \mathrm{wt}(\mathbf{k})$, and
     the shift compatibility $(\mathbf{k} - \mathbf{1})^\dagger = \mathbf{k}^\vee - \mathbf{1}$.
2. **Bradley--Zhao and Schlesinger--Zudilin $q$MZVs**:
   - `MultipleZeta.bradleyZhaoQMZV`: $\zeta_q^{\mathrm{BZ}}(\mathbf{k}) =
     \sum_{m_1 > \dots > m_r > 0} \prod_{i=1}^r \frac{q^{m_i (k_i - 1)}}{(1 - q^{m_i})^{k_i}}$.
   - `MultipleZeta.schlesingerZudilinQMZV`: $\zeta_q^{\mathrm{SZ}}(\mathbf{k}) =
     \sum_{m_1 > \dots > m_r > 0} \prod_{i=1}^r \frac{q^{m_i k_i}}{(1 - q^{m_i})^{k_i}}$.
   - Absolute summability on $0 < q < 1$, nonnegativity/positivity, and the classical limit
     $\lim_{q \to 1^-} (1 - q)^{\mathrm{wt}(\mathbf{k})}\,\zeta_q^{\mathrm{BZ}}(\mathbf{k}) =
     \zeta(\mathbf{k})$.

## Main declarations

- `MultipleZeta.IsAdmissible`, `MultipleZeta.IsSZAdmissible`
- `MultipleZeta.szDual`, `MultipleZeta.mzvDual`
- `MultipleZeta.szDual_szDual`, `MultipleZeta.mzvDual_mzvDual`, `MultipleZeta.sum_mzvDual`,
  `MultipleZeta.szDual_map_pred`
- `MultipleZeta.bradleyZhaoTerm`, `MultipleZeta.bradleyZhaoQMZV`,
  `MultipleZeta.schlesingerZudilinTerm`, `MultipleZeta.schlesingerZudilinQMZV`
- `MultipleZeta.summable_bradleyZhaoTerm`, `MultipleZeta.summable_schlesingerZudilinTerm`,
  `MultipleZeta.tendsto_bradleyZhaoQMZV_multipleZeta`
-/

public section

namespace MultipleZeta

open Filter Finset
open scoped Topology

/-! ### Admissibility Predicates -/

section Admissibility

/-- Admissibility of a multiple zeta / Bradley--Zhao index list $\mathbf{k} \in \mathbb{N}^r$:
every entry satisfies $k_i \ge 1$, and when $\mathbf{k}$ is nonempty, its leading entry satisfies
$k_1 \ge 2$. The empty index `[]` is admissible. -/
def IsAdmissible (k : List ℕ) : Prop :=
  (∀ c ∈ k, 1 ≤ c) ∧ ∀ h : k ≠ [], 2 ≤ k.head h

/-- Definitional expansion of `MultipleZeta.IsAdmissible`. -/
theorem isAdmissible_def (k : List ℕ) :
    IsAdmissible k ↔ (∀ c ∈ k, 1 ≤ c) ∧ ∀ h : k ≠ [], 2 ≤ k.head h :=
  Iff.rfl

/-- The empty index `[]` is admissible. -/
@[simp]
theorem isAdmissible_nil : IsAdmissible [] :=
  ⟨fun _ h ↦ (List.not_mem_nil h).elim, fun h ↦ (h rfl).elim⟩

/-- A nonempty index `a :: ks` is admissible iff `2 ≤ a` and every entry of `ks` is at least
`1`. -/
@[grind =]
theorem isAdmissible_cons (a : ℕ) (ks : List ℕ) :
    IsAdmissible (a :: ks) ↔ 2 ≤ a ∧ ∀ c ∈ ks, 1 ≤ c := by
  refine ⟨fun ⟨hpos, hhead⟩ ↦ ⟨hhead (List.cons_ne_nil a ks),
    fun c hc ↦ hpos c (List.mem_cons_of_mem a hc)⟩, fun ⟨ha, hks⟩ ↦ ⟨?_, ?_⟩⟩
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · omega
    · exact hks c hc'
  · intro _
    exact ha

/-- Every entry of an admissible index list is at least `1`. -/
theorem IsAdmissible.pos {k : List ℕ} (hk : IsAdmissible k) : ∀ c ∈ k, 1 ≤ c :=
  hk.1

/-- The leading entry of a nonempty admissible index list is at least `2`. -/
theorem IsAdmissible.two_le_head {k : List ℕ} (hk : IsAdmissible k) (h : k ≠ []) :
    2 ≤ k.head h :=
  hk.2 h

/-- Admissibility of a Schlesinger--Zudilin index list $\mathbf{k} \in \mathbb{N}_0^r$: when
nonempty, its leading entry satisfies $k_1 \ge 1$. The empty index `[]` is SZ-admissible. -/
def IsSZAdmissible (k : List ℕ) : Prop :=
  ∀ h : k ≠ [], 1 ≤ k.head h

/-- Definitional expansion of `MultipleZeta.IsSZAdmissible`. -/
theorem isSZAdmissible_def (k : List ℕ) :
    IsSZAdmissible k ↔ ∀ h : k ≠ [], 1 ≤ k.head h :=
  Iff.rfl

/-- The empty index `[]` is SZ-admissible. -/
@[simp]
theorem isSZAdmissible_nil : IsSZAdmissible [] :=
  fun h ↦ (h rfl).elim

/-- A nonempty index `a :: ks` is SZ-admissible iff `1 ≤ a`. -/
@[simp, grind =]
theorem isSZAdmissible_cons (a : ℕ) (ks : List ℕ) :
    IsSZAdmissible (a :: ks) ↔ 1 ≤ a :=
  ⟨fun h ↦ h (List.cons_ne_nil a ks), fun h _ ↦ h⟩

/-- Concatenation of two SZ-admissible lists is SZ-admissible. -/
theorem IsSZAdmissible.append {a b : List ℕ} (ha : IsSZAdmissible a) (hb : IsSZAdmissible b) :
    IsSZAdmissible (a ++ b) := by
  cases a with
  | nil => simpa using hb
  | cons x xs =>
    rw [List.cons_append, isSZAdmissible_cons]
    exact (isSZAdmissible_cons x xs).mp ha

/-- Shifting every entry of a list up by `1` produces an admissible list iff the original list
is SZ-admissible. -/
@[simp]
theorem isAdmissible_map_succ_iff (k : List ℕ) :
    IsAdmissible (k.map (· + 1)) ↔ IsSZAdmissible k := by
  cases k with
  | nil => simp
  | cons a ks =>
    simp only [List.map_cons, isAdmissible_cons, List.mem_map, isSZAdmissible_cons]
    constructor
    · rintro ⟨ha, _⟩; omega
    · intro ha; refine ⟨by omega, ?_⟩; rintro c ⟨x, _, rfl⟩; omega

/-- A list with positive entries is admissible iff subtracting `1` entrywise yields an
SZ-admissible list. -/
theorem isSZAdmissible_map_pred_iff {k : List ℕ} (hpos : ∀ c ∈ k, 1 ≤ c) :
    IsSZAdmissible (k.map (· - 1)) ↔ IsAdmissible k := by
  have hcancel : (k.map (· - 1)).map (· + 1) = k := by
    rw [List.map_map]
    exact (List.map_congr_left fun c hc ↦ by
      have hc1 := hpos c hc
      dsimp only [Function.comp_def, id_eq]
      omega).trans (List.map_id _)
  rw [← isAdmissible_map_succ_iff, hcancel]

end Admissibility

/-! ### Zagier and Zhao Duality Indices -/

section DualityIndices

/-- The Schlesinger--Zudilin dual index $\mathbf{k}^\dagger$: writing a nonempty SZ-admissible
index in block form $(k_1, \{0\}^{d_1}, \dots, k_r, \{0\}^{d_r})$ with $k_j \ge 1$ and
$d_j \ge 0$, it produces $(d_r + 1, \{0\}^{k_r - 1}, \dots, d_1 + 1, \{0\}^{k_1 - 1})$. -/
def szDual : List ℕ → List ℕ
  | [] => []
  | k :: tail =>
    let d := (tail.takeWhile (· == 0)).length
    szDual (tail.drop d) ++ (d + 1) :: List.replicate (k - 1) 0
termination_by l => l.length
decreasing_by
  simp_wf

/-- The SZ-dual of the empty index is empty. -/
@[simp, grind =]
theorem szDual_nil : szDual [] = [] := by
  simp [szDual]

private lemma takeWhile_eq_zero_append {l : List ℕ} :
    List.replicate (l.takeWhile (· == 0)).length 0 ++
      l.drop (l.takeWhile (· == 0)).length = l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases ha : a == 0
    · have ha0 : a = 0 := beq_iff_eq.mp ha
      subst ha0
      simp only [List.takeWhile_cons, beq_self_eq_true, ↓reduceIte, List.length_cons,
        List.replicate_succ, List.cons_append, List.drop_succ_cons, List.cons.injEq, true_and]
      exact ih
    · simp [ha]

private lemma isSZAdmissible_drop_takeWhile_zero (l : List ℕ) :
    IsSZAdmissible (l.drop (l.takeWhile (· == 0)).length) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases ha : a == 0
    · simp only [List.takeWhile_cons, ha, ↓reduceIte, List.length_cons, List.drop_succ_cons]
      exact ih
    · simp only [List.takeWhile_cons, ha, Bool.false_eq_true, ↓reduceIte, List.length_nil,
        List.drop_zero, isSZAdmissible_cons]
      have ha0 : a ≠ 0 := fun h ↦ ha (beq_iff_eq.mpr h)
      omega

private lemma takeWhile_zero_replicate_append (d : ℕ) {rest : List ℕ}
    (hrest : IsSZAdmissible rest) :
    ((List.replicate d 0 ++ rest).takeWhile (· == 0)) = List.replicate d 0 := by
  induction d with
  | zero =>
    cases rest with
    | nil => simp
    | cons a t =>
      have ha : 1 ≤ a := (isSZAdmissible_cons a t).mp hrest
      have ha0 : (a == 0) = false := beq_false_of_ne (by omega)
      simp [ha0]
  | succ d ih =>
    simp [List.replicate_succ, List.cons_append, ih]

/-- Explicit block recurrence for `MultipleZeta.szDual`: peeling off a leading block
$(k, \{0\}^d)$ followed by an SZ-admissible tail `rest` reverses the order of dualized blocks. -/
theorem szDual_cons_block (k d : ℕ) {rest : List ℕ} (hrest : IsSZAdmissible rest) :
    szDual (k :: List.replicate d 0 ++ rest) =
      szDual rest ++ (d + 1) :: List.replicate (k - 1) 0 := by
  rw [List.cons_append]
  conv_lhs => unfold szDual
  dsimp only
  have htw : ((List.replicate d 0 ++ rest).takeWhile (· == 0)).length = d := by
    rw [takeWhile_zero_replicate_append d hrest, List.length_replicate]
  rw [htw, List.drop_left' (List.length_replicate)]

/-- Evaluation of `MultipleZeta.szDual` on a single SZ-block `(k :: List.replicate d 0)`. -/
@[simp, grind =]
theorem szDual_block (k d : ℕ) :
    szDual (k :: List.replicate d 0) = (d + 1) :: List.replicate (k - 1) 0 := by
  have h := szDual_cons_block k d (rest := []) isSZAdmissible_nil
  simpa using h

private lemma szDual_block_rec (P : List ℕ → Prop) (hnil : P [])
    (hstep : ∀ k₁ d rest, 1 ≤ k₁ → IsSZAdmissible rest → P rest →
      P (k₁ :: List.replicate d 0 ++ rest))
    {k : List ℕ} (hk : IsSZAdmissible k) : P k := by
  suffices h : ∀ n : ℕ, ∀ k : List ℕ, k.length ≤ n → IsSZAdmissible k → P k from
    h k.length k le_rfl hk
  intro n
  induction n with
  | zero =>
    intro k hlen _
    cases k with
    | nil => exact hnil
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro k hlen hk
    cases k with
    | nil => exact hnil
    | cons k₁ tail =>
      have hk₁ : 1 ≤ k₁ := (isSZAdmissible_cons k₁ tail).mp hk
      let d := (tail.takeWhile (· == 0)).length
      let rest := tail.drop d
      have hk_eq : k₁ :: tail = k₁ :: List.replicate d 0 ++ rest := by
        rw [List.cons_append, takeWhile_eq_zero_append]
      have hrest : IsSZAdmissible rest := isSZAdmissible_drop_takeWhile_zero tail
      have hrest_len : rest.length ≤ n := by
        simp only [List.length_cons] at hlen
        simp only [rest, List.length_drop]
        omega
      rw [hk_eq]
      exact hstep k₁ d rest hk₁ hrest (ih rest hrest_len hrest)

/-- `MultipleZeta.szDual` reverses concatenation on SZ-admissible lists:
$(a \mathbin{+\!\!+} b)^\dagger = b^\dagger \mathbin{+\!\!+} a^\dagger$. -/
theorem szDual_append {a b : List ℕ} (ha : IsSZAdmissible a) (hb : IsSZAdmissible b) :
    szDual (a ++ b) = szDual b ++ szDual a := by
  refine szDual_block_rec (fun a ↦ szDual (a ++ b) = szDual b ++ szDual a)
    (by simp) (fun k d rest _ hrest ih ↦ ?_) ha
  rw [List.append_assoc, szDual_cons_block k d (hrest.append hb),
    szDual_cons_block k d hrest, ih, List.append_assoc]

/-- `MultipleZeta.szDual` preserves SZ-admissibility. -/
theorem isSZAdmissible_szDual {k : List ℕ} (hk : IsSZAdmissible k) :
    IsSZAdmissible (szDual k) := by
  refine szDual_block_rec (fun k ↦ IsSZAdmissible (szDual k))
    (by simp) (fun k₁ d rest _ hrest ih ↦ ?_) hk
  rw [szDual_cons_block k₁ d hrest]
  exact ih.append ((isSZAdmissible_cons (d + 1) _).mpr (by omega))

/-- `MultipleZeta.szDual` is an involution on SZ-admissible lists. -/
@[simp]
theorem szDual_szDual {k : List ℕ} (hk : IsSZAdmissible k) : szDual (szDual k) = k := by
  refine szDual_block_rec (fun k ↦ szDual (szDual k) = k)
    (by simp) (fun k₁ d rest hk₁ hrest ih ↦ ?_) hk
  have hblock_adm : IsSZAdmissible ((d + 1) :: List.replicate (k₁ - 1) 0) :=
    (isSZAdmissible_cons (d + 1) _).mpr (by omega)
  rw [szDual_cons_block k₁ d hrest,
    szDual_append (isSZAdmissible_szDual hrest) hblock_adm, szDual_block, ih]
  simp only [Nat.add_sub_cancel, List.cons_append, List.cons.injEq]
  exact ⟨by omega, trivial⟩

/-- The Zagier multiple zeta dual index $\mathbf{k}^\vee$: for an admissible index
$\mathbf{k} = (k_1 + 1, \{1\}^{d_1 - 1}, \dots, k_r + 1, \{1\}^{d_r - 1})$ with
$k_j, d_j \ge 1$, it equals $(d_r + 1, \{1\}^{k_r - 1}, \dots, d_1 + 1, \{1\}^{k_1 - 1})$.
Defined via the SZ-dual by shifting entries by `1`. -/
def mzvDual (k : List ℕ) : List ℕ :=
  (szDual (k.map (· - 1))).map (· + 1)

/-- Definitional characterization of `MultipleZeta.mzvDual`. -/
theorem mzvDual_def (k : List ℕ) :
    mzvDual k = (szDual (k.map (· - 1))).map (· + 1) := by
  unfold mzvDual
  rfl

/-- The MZV-dual of the empty index is empty. -/
@[simp, grind =]
theorem mzvDual_nil : mzvDual [] = [] := by
  simp [mzvDual_def]

/-- Shift compatibility between MZV-duality and SZ-duality:
$(\mathbf{k} - \mathbf{1})^\dagger = \mathbf{k}^\vee - \mathbf{1}$ for all `k : List ℕ`. -/
theorem szDual_map_pred (k : List ℕ) :
    szDual (k.map (· - 1)) = (mzvDual k).map (· - 1) := by
  rw [mzvDual_def, List.map_map]
  refine (List.map_congr_left fun x _ ↦ ?_).trans (List.map_id _) |>.symm
  dsimp only [Function.comp_def, id_eq]
  omega

/-- Block recurrence for `MultipleZeta.mzvDual`: peeling off a leading block
`((k + 2) :: List.replicate d 1)` followed by an admissible tail `rest` reverses the order of
dualized blocks into `(d + 2) :: List.replicate k 1`. -/
theorem mzvDual_cons_block (k d : ℕ) {rest : List ℕ} (hrest : IsAdmissible rest) :
    mzvDual ((k + 2) :: List.replicate d 1 ++ rest) =
      mzvDual rest ++ (d + 2) :: List.replicate k 1 := by
  have hrest_sz : IsSZAdmissible (rest.map (· - 1)) :=
    (isSZAdmissible_map_pred_iff hrest.pos).mpr hrest
  rw [mzvDual_def, List.cons_append, List.map_cons, List.map_append, List.map_replicate,
    show k + 2 - 1 = k + 1 by omega, show (1 : ℕ) - 1 = 0 by omega, ← List.cons_append,
    szDual_cons_block (k + 1) d hrest_sz, List.map_append, List.map_cons, List.map_replicate,
    Nat.add_sub_cancel]
  rfl

/-- Every entry of `mzvDual k` is at least `1`. -/
theorem mzvDual_pos (k : List ℕ) : ∀ c ∈ mzvDual k, 1 ≤ c := by
  intro c hc
  rw [mzvDual_def, List.mem_map] at hc
  rcases hc with ⟨x, _, rfl⟩
  omega

/-- `MultipleZeta.mzvDual` preserves admissibility. -/
theorem isAdmissible_mzvDual {k : List ℕ} (hk : IsAdmissible k) : IsAdmissible (mzvDual k) := by
  rw [mzvDual_def, isAdmissible_map_succ_iff]
  exact isSZAdmissible_szDual ((isSZAdmissible_map_pred_iff hk.pos).mpr hk)

/-- `MultipleZeta.mzvDual` is an involution on admissible indices. -/
@[simp]
theorem mzvDual_mzvDual {k : List ℕ} (hk : IsAdmissible k) : mzvDual (mzvDual k) = k := by
  have hsz : IsSZAdmissible (k.map (· - 1)) := (isSZAdmissible_map_pred_iff hk.pos).mpr hk
  rw [mzvDual_def, ← szDual_map_pred, szDual_szDual hsz, List.map_map]
  refine (List.map_congr_left fun c hc ↦ ?_).trans (List.map_id _)
  have hc1 := hk.pos c hc
  dsimp only [Function.comp_def, id_eq]
  omega

private lemma sum_add_length_szDual {k : List ℕ} (hk : IsSZAdmissible k) :
    (szDual k).sum + (szDual k).length = k.sum + k.length := by
  refine szDual_block_rec (fun k ↦ (szDual k).sum + (szDual k).length = k.sum + k.length)
    (by simp) (fun k₁ d rest hk₁ hrest ih ↦ ?_) hk
  rw [szDual_cons_block k₁ d hrest]
  simp only [List.sum_append, List.sum_cons, List.sum_replicate, smul_eq_mul, mul_zero,
    add_zero, List.length_append, List.length_cons, List.length_replicate,
    List.cons_append] at ih ⊢
  omega

private lemma sum_map_succ (l : List ℕ) : (l.map (· + 1)).sum = l.sum + l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

/-- `MultipleZeta.mzvDual` preserves the total weight `List.sum` on admissible indices. -/
@[simp]
theorem sum_mzvDual {k : List ℕ} (hk : IsAdmissible k) : (mzvDual k).sum = k.sum := by
  have hsz : IsSZAdmissible (k.map (· - 1)) := (isSZAdmissible_map_pred_iff hk.pos).mpr hk
  have hwt := sum_add_length_szDual hsz
  have hcancel : (k.map (· - 1)).map (· + 1) = k := by
    rw [List.map_map]
    refine (List.map_congr_left fun c hc ↦ ?_).trans (List.map_id _)
    have hc1 := hk.pos c hc
    dsimp only [Function.comp_def, id_eq]
    omega
  calc
    (mzvDual k).sum = ((szDual (k.map (· - 1))).map (· + 1)).sum := by rw [mzvDual_def]
    _ = (szDual (k.map (· - 1))).sum + (szDual (k.map (· - 1))).length := sum_map_succ _
    _ = (k.map (· - 1)).sum + (k.map (· - 1)).length := hwt
    _ = ((k.map (· - 1)).map (· + 1)).sum := (sum_map_succ _).symm
    _ = k.sum := by rw [hcancel]

end DualityIndices

/-! ### Bradley--Zhao and Schlesinger--Zudilin $q$MZVs -/

section QModels

/-- Individual summand of the Bradley--Zhao $q$MZV series at parameter $q \in \mathbb{R}$,
index list $\mathbf{k} = (k_1, \dots, k_r)$, and strictly decreasing tuple
$m_1 > \dots > m_r > 0$ (`m.1 i + 1`). -/
noncomputable def bradleyZhaoTerm (q : ℝ) (k : List ℕ)
    (m : {m : Fin k.length → ℕ // StrictAnti m}) : ℝ :=
  ∏ i : Fin k.length, q ^ ((m.val i + 1) * (k[i] - 1)) / (1 - q ^ (m.val i + 1)) ^ k[i]

/-- Definitional expansion of `MultipleZeta.bradleyZhaoTerm`. -/
theorem bradleyZhaoTerm_def (q : ℝ) (k : List ℕ)
    (m : {m : Fin k.length → ℕ // StrictAnti m}) :
    bradleyZhaoTerm q k m =
      ∏ i : Fin k.length, q ^ ((m.val i + 1) * (k[i] - 1)) / (1 - q ^ (m.val i + 1)) ^ k[i] := by
  unfold bradleyZhaoTerm
  rfl

/-- The Bradley--Zhao $q$-multiple zeta value
$\zeta_q^{\mathrm{BZ}}(k_1, \dots, k_r) = \sum_{m_1 > \dots > m_r > 0}
\prod_{i=1}^r \frac{q^{m_i (k_i - 1)}}{(1 - q^{m_i})^{k_i}}$ with
$\zeta_q^{\mathrm{BZ}}(\varnothing) = 1$. -/
noncomputable def bradleyZhaoQMZV (q : ℝ) (k : List ℕ) : ℝ :=
  ∑' m : {m : Fin k.length → ℕ // StrictAnti m}, bradleyZhaoTerm q k m

/-- Definitional expansion of `MultipleZeta.bradleyZhaoQMZV`. -/
theorem bradleyZhaoQMZV_def (q : ℝ) (k : List ℕ) :
    bradleyZhaoQMZV q k =
      ∑' m : {m : Fin k.length → ℕ // StrictAnti m}, bradleyZhaoTerm q k m := by
  unfold bradleyZhaoQMZV
  rfl

/-- At the empty index `[]`, `bradleyZhaoQMZV q [] = 1`. -/
@[simp, grind =]
theorem bradleyZhaoQMZV_nil (q : ℝ) : bradleyZhaoQMZV q [] = 1 := by
  rw [bradleyZhaoQMZV_def]
  dsimp only [List.length_nil]
  rw [← strictAntiFinZeroEquiv.symm.tsum_eq, tsum_fintype]
  simp [bradleyZhaoTerm_def]

/-- Individual summand of the Schlesinger--Zudilin $q$MZV series at parameter $q \in \mathbb{R}$,
index list $\mathbf{k} = (k_1, \dots, k_r)$, and strictly decreasing tuple
$m_1 > \dots > m_r > 0$ (`m.1 i + 1`). -/
noncomputable def schlesingerZudilinTerm (q : ℝ) (k : List ℕ)
    (m : {m : Fin k.length → ℕ // StrictAnti m}) : ℝ :=
  ∏ i : Fin k.length, q ^ ((m.val i + 1) * k[i]) / (1 - q ^ (m.val i + 1)) ^ k[i]

/-- Definitional expansion of `MultipleZeta.schlesingerZudilinTerm`. -/
theorem schlesingerZudilinTerm_def (q : ℝ) (k : List ℕ)
    (m : {m : Fin k.length → ℕ // StrictAnti m}) :
    schlesingerZudilinTerm q k m =
      ∏ i : Fin k.length, q ^ ((m.val i + 1) * k[i]) / (1 - q ^ (m.val i + 1)) ^ k[i] := by
  unfold schlesingerZudilinTerm
  rfl

/-- The Schlesinger--Zudilin $q$-multiple zeta value
$\zeta_q^{\mathrm{SZ}}(k_1, \dots, k_r) = \sum_{m_1 > \dots > m_r > 0}
\prod_{i=1}^r \frac{q^{m_i k_i}}{(1 - q^{m_i})^{k_i}}$ with
$\zeta_q^{\mathrm{SZ}}(\varnothing) = 1$. -/
noncomputable def schlesingerZudilinQMZV (q : ℝ) (k : List ℕ) : ℝ :=
  ∑' m : {m : Fin k.length → ℕ // StrictAnti m}, schlesingerZudilinTerm q k m

/-- Definitional expansion of `MultipleZeta.schlesingerZudilinQMZV`. -/
theorem schlesingerZudilinQMZV_def (q : ℝ) (k : List ℕ) :
    schlesingerZudilinQMZV q k =
      ∑' m : {m : Fin k.length → ℕ // StrictAnti m}, schlesingerZudilinTerm q k m := by
  unfold schlesingerZudilinQMZV
  rfl

/-- At the empty index `[]`, `schlesingerZudilinQMZV q [] = 1`. -/
@[simp, grind =]
theorem schlesingerZudilinQMZV_nil (q : ℝ) : schlesingerZudilinQMZV q [] = 1 := by
  rw [schlesingerZudilinQMZV_def]
  dsimp only [List.length_nil]
  rw [← strictAntiFinZeroEquiv.symm.tsum_eq, tsum_fintype]
  simp [schlesingerZudilinTerm_def]

/-- Positivity of each `bradleyZhaoTerm` for $0 < q < 1$. -/
theorem bradleyZhaoTerm_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : List ℕ)
    (m : {m : Fin k.length → ℕ // StrictAnti m}) : 0 < bradleyZhaoTerm q k m := by
  rw [bradleyZhaoTerm_def]
  refine Finset.prod_pos fun i _ ↦ ?_
  have hqp : q ^ (m.val i + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero _)
  exact div_pos (pow_pos hq0 _) (pow_pos (sub_pos.mpr hqp) _)

/-- Nonnegativity of `bradleyZhaoQMZV` for $0 < q < 1$. -/
theorem bradleyZhaoQMZV_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : List ℕ) :
    0 ≤ bradleyZhaoQMZV q k :=
  tsum_nonneg fun m ↦ (bradleyZhaoTerm_pos hq0 hq1 k m).le

/-- Positivity of each `schlesingerZudilinTerm` for $0 < q < 1$. -/
theorem schlesingerZudilinTerm_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : List ℕ)
    (m : {m : Fin k.length → ℕ // StrictAnti m}) : 0 < schlesingerZudilinTerm q k m := by
  rw [schlesingerZudilinTerm_def]
  refine Finset.prod_pos fun i _ ↦ ?_
  have hqp : q ^ (m.val i + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero _)
  exact div_pos (pow_pos hq0 _) (pow_pos (sub_pos.mpr hqp) _)

/-- Nonnegativity of `schlesingerZudilinQMZV` for $0 < q < 1$. -/
theorem schlesingerZudilinQMZV_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : List ℕ) :
    0 ≤ schlesingerZudilinQMZV q k :=
  tsum_nonneg fun m ↦ (schlesingerZudilinTerm_pos hq0 hq1 k m).le

private def strictAntiConsInj (r : ℕ) :
    {m : Fin (r + 1) → ℕ // StrictAnti m} → Σ M : ℕ, (Fin r → Fin (M + 1)) :=
  fun m ↦ ⟨m.val 0, fun i ↦ ⟨m.val i.succ, Nat.lt_succ_of_lt (m.property (Fin.succ_pos i))⟩⟩

private lemma strictAntiConsInj_injective (r : ℕ) :
    Function.Injective (strictAntiConsInj r) := by
  intro m₁ m₂ h
  ext j
  refine Fin.cases (congrArg Sigma.fst h) (fun i ↦ ?_) j
  exact congrArg (fun p : Σ M : ℕ, (Fin r → Fin (M + 1)) ↦ (p.2 i : ℕ)) h

private lemma summable_headPow_strictAnti {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (r : ℕ) :
    Summable fun m : {m : Fin (r + 1) → ℕ // StrictAnti m} ↦ q ^ (m.val 0 + 1) := by
  let g : (Σ M : ℕ, (Fin r → Fin (M + 1))) → ℝ := fun p ↦ q ^ (p.1 + 1)
  have hg_fib : ∀ M : ℕ, Summable (fun f : Fin r → Fin (M + 1) ↦ g ⟨M, f⟩) := fun M ↦
    (hasSum_fintype _).summable
  have hg_sum : Summable fun M : ℕ ↦ ∑' f : Fin r → Fin (M + 1), g ⟨M, f⟩ := by
    have hrewrite : (fun M : ℕ ↦ ∑' f : Fin r → Fin (M + 1), g ⟨M, f⟩) =
        fun M : ℕ ↦ q * (((M : ℕ) : ℝ) + 1) ^ r * q ^ M := by
      ext M
      rw [tsum_fintype]
      simp only [g, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, pow_succ']
      push_cast
      ring
    rw [hrewrite]
    have hnorm : ‖q‖ < 1 := by
      rw [Real.norm_of_nonneg hq0.le]
      exact hq1
    have hbase : Summable fun M : ℕ ↦ ((M : ℝ) ^ r * q ^ M) :=
      summable_pow_mul_geometric_of_norm_lt_one r hnorm
    have hshift : Summable fun M : ℕ ↦ ((M + 1 : ℝ) ^ r * q ^ (M + 1)) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1 (f := fun M : ℕ ↦ (M : ℝ) ^ r * q ^ M)).mpr hbase
    refine (hshift.congr fun M ↦ ?_)
    rw [pow_succ']
    ring
  have hg : Summable g :=
    (summable_sigma_of_nonneg fun _ ↦ pow_nonneg hq0.le _).mpr ⟨hg_fib, hg_sum⟩
  exact hg.comp_injective (strictAntiConsInj_injective r)

/-- Summability of `schlesingerZudilinTerm` for every SZ-admissible index $\mathbf{k}$ and
$0 < q < 1$. -/
theorem summable_schlesingerZudilinTerm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : List ℕ}
    (hk : IsSZAdmissible k) :
    Summable (schlesingerZudilinTerm q k) := by
  cases k with
  | nil =>
    let : Fintype {m : Fin 0 → ℕ // StrictAnti m} :=
      Fintype.ofEquiv Unit strictAntiFinZeroEquiv.symm
    exact (hasSum_fintype _).summable
  | cons k₁ ks =>
    have hk₁ : 1 ≤ k₁ := (isSZAdmissible_cons k₁ ks).mp hk
    let C : ℝ := ∏ i : Fin (k₁ :: ks).length, (1 - q)⁻¹ ^ (k₁ :: ks)[i]
    have hle : ∀ m : {m : Fin (k₁ :: ks).length → ℕ // StrictAnti m},
        schlesingerZudilinTerm q (k₁ :: ks) m ≤ C * q ^ (m.val 0 + 1) := fun m ↦ by
      rw [schlesingerZudilinTerm_def]
      change (∏ i : Fin (ks.length + 1), q ^ ((m.val i + 1) * (k₁ :: ks)[i]) /
          (1 - q ^ (m.val i + 1)) ^ (k₁ :: ks)[i]) ≤
        (∏ i : Fin (ks.length + 1), (1 - q)⁻¹ ^ (k₁ :: ks)[i]) * q ^ (m.val 0 + 1)
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, mul_right_comm]
      refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun i _ ↦ div_nonneg (pow_nonneg hq0.le _)
        (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)) _)) (by positivity)
      · have hq0_le : q ^ ((m.val 0 + 1) * k₁) ≤ q ^ (m.val 0 + 1) :=
          pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_mul_of_pos_right _ hk₁)
        have hden : 1 - q ≤ 1 - q ^ (m.val 0 + 1) :=
          sub_le_sub_left (pow_le_of_le_one hq0.le hq1.le (Nat.succ_ne_zero _)) 1
        have h1q : 0 < 1 - q := sub_pos.mpr hq1
        have hden_pow : (1 - q) ^ k₁ ≤ (1 - q ^ (m.val 0 + 1)) ^ k₁ :=
          pow_le_pow_left₀ h1q.le hden k₁
        change q ^ ((m.val 0 + 1) * k₁) / (1 - q ^ (m.val 0 + 1)) ^ k₁ ≤
          (1 - q)⁻¹ ^ k₁ * q ^ (m.val 0 + 1)
        rw [div_eq_mul_inv, mul_comm, inv_pow]
        exact mul_le_mul (inv_anti₀ (pow_pos h1q _) hden_pow) hq0_le
          (pow_nonneg hq0.le _) (by positivity)
      · refine Finset.prod_le_prod₀ (fun i _ ↦ div_nonneg (pow_nonneg hq0.le _)
          (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)) _)) fun i _ ↦ ?_
        dsimp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ]
        have hnum : q ^ ((m.val i.succ + 1) * ks[(i : ℕ)]) ≤ 1 := pow_le_one₀ hq0.le hq1.le
        have hden : 1 - q ≤ 1 - q ^ (m.val i.succ + 1) :=
          sub_le_sub_left (pow_le_of_le_one hq0.le hq1.le (Nat.succ_ne_zero _)) 1
        have h1q : 0 < 1 - q := sub_pos.mpr hq1
        have hden_pow : (1 - q) ^ ks[(i : ℕ)] ≤ (1 - q ^ (m.val i.succ + 1)) ^ ks[(i : ℕ)] :=
          pow_le_pow_left₀ h1q.le hden _
        calc
          q ^ ((m.val i.succ + 1) * ks[(i : ℕ)]) / (1 - q ^ (m.val i.succ + 1)) ^ ks[(i : ℕ)]
              = q ^ ((m.val i.succ + 1) * ks[(i : ℕ)]) *
                  ((1 - q ^ (m.val i.succ + 1)) ^ ks[(i : ℕ)])⁻¹ :=
                div_eq_mul_inv _ _
          _ ≤ 1 * ((1 - q) ^ ks[(i : ℕ)])⁻¹ :=
                mul_le_mul hnum (inv_anti₀ (pow_pos h1q _) hden_pow)
                  (inv_nonneg.mpr (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)) _))
                  zero_le_one
          _ = (1 - q)⁻¹ ^ ks[(i : ℕ)] := by rw [one_mul, inv_pow]
    exact Summable.of_nonneg_of_le
      (fun m ↦ (schlesingerZudilinTerm_pos hq0 hq1 (k₁ :: ks) m).le) hle
      ((summable_headPow_strictAnti hq0 hq1 ks.length).mul_left C)

/-- Summability of `bradleyZhaoTerm` for every admissible index $\mathbf{k}$ and $0 < q < 1$. -/
theorem summable_bradleyZhaoTerm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : List ℕ}
    (hk : IsAdmissible k) :
    Summable (bradleyZhaoTerm q k) := by
  have hsz : IsSZAdmissible (k.map (· - 1)) := (isSZAdmissible_map_pred_iff hk.pos).mpr hk
  have hsum := summable_schlesingerZudilinTerm hq0 hq1 hsz
  let C : ℝ := (1 - q)⁻¹ ^ k.length
  let g : {m : Fin k.length → ℕ // StrictAnti m} →
      {m : Fin (k.map (· - 1)).length → ℕ // StrictAnti m} :=
    fun m ↦ ⟨fun i ↦ m.val (Fin.cast (List.length_map _) i),
      fun _ _ hab ↦ m.property (Fin.cast_strictMono (List.length_map _) hab)⟩
  have hg_inj : Function.Injective g := by
    intro m₁ m₂ h
    ext i
    exact congrArg (fun x ↦ x.val (Fin.cast (List.length_map _).symm i)) h
  have hsum' : Summable (fun m : {m : Fin k.length → ℕ // StrictAnti m} ↦
      schlesingerZudilinTerm q (k.map (· - 1)) (g m)) :=
    hsum.comp_injective hg_inj
  refine Summable.of_nonneg_of_le
    (fun m ↦ (bradleyZhaoTerm_pos hq0 hq1 k m).le) (fun m ↦ ?_) (hsum'.mul_left C)
  rw [bradleyZhaoTerm_def, schlesingerZudilinTerm_def]
  have hterm_eq : (∏ i : Fin (k.map (· - 1)).length,
        q ^ (((g m).val i + 1) * (k.map (· - 1))[i]) /
          (1 - q ^ ((g m).val i + 1)) ^ (k.map (· - 1))[i]) =
      ∏ i : Fin k.length, q ^ ((m.val i + 1) * (k[i] - 1)) /
        (1 - q ^ (m.val i + 1)) ^ (k[i] - 1) := by
    refine Fintype.prod_equiv (finCongr (List.length_map _)) _ _ fun i ↦ ?_
    simp [g, Fin.cast]
  rw [hterm_eq]
  have hcard : C = ∏ _ : Fin k.length, (1 - q)⁻¹ := by simp [C]
  rw [hcard, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ ↦ div_nonneg (pow_nonneg hq0.le _)
    (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)) _)) fun i _ ↦ ?_
  have hki : 1 ≤ k[i] := hk.pos k[i] (List.getElem_mem _)
  have hsub : 1 - q ≤ 1 - q ^ (m.val i + 1) :=
    sub_le_sub_left (pow_le_of_le_one hq0.le hq1.le (Nat.succ_ne_zero _)) 1
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1qm : 0 < 1 - q ^ (m.val i + 1) :=
    sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero _))
  have hki_eq : k[i] = (k[i] - 1) + 1 := (Nat.sub_add_cancel hki).symm
  calc
    q ^ ((m.val i + 1) * (k[i] - 1)) / (1 - q ^ (m.val i + 1)) ^ k[i]
        = (1 - q ^ (m.val i + 1))⁻¹ *
            (q ^ ((m.val i + 1) * (k[i] - 1)) / (1 - q ^ (m.val i + 1)) ^ (k[i] - 1)) := by
          conv_lhs => arg 2; rw [hki_eq, pow_succ]
          field_simp [h1qm.ne']
    _ ≤ (1 - q)⁻¹ *
          (q ^ ((m.val i + 1) * (k[i] - 1)) / (1 - q ^ (m.val i + 1)) ^ (k[i] - 1)) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ h1q hsub)
          (div_nonneg (pow_nonneg hq0.le _)
            (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)) _))

private lemma one_sub_div_one_sub_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {m : ℕ}
    (hm : 1 ≤ m) :
    (1 - q) / (1 - q ^ m) ≤ (1 + (m : ℝ) * (1 - q)) / (m : ℝ) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hqm : 0 < 1 - q ^ m := sub_pos.mpr (pow_lt_one₀ hq0 hq1 (by omega))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [div_le_div_iff₀ hqm hm_pos]
  have hgeom : 1 - q ^ m = (1 - q) * ∑ j ∈ Finset.range m, q ^ j := by
    rw [mul_comm, geom_sum_mul_neg]
  have hsum_le : (m : ℝ) ≤ (∑ j ∈ Finset.range m, q ^ j) + (m : ℝ) * (1 - q ^ m) := by
    have hterm : ∀ j ∈ Finset.range m, 1 - q ^ j ≤ 1 - q ^ m := fun j hj ↦ by
      have hjm : j ≤ m := (Finset.mem_range.mp hj).le
      exact sub_le_sub_left (pow_le_pow_of_le_one hq0 hq1.le hjm) 1
    have hsum := Finset.sum_le_sum hterm
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at hsum
    linarith
  rw [hgeom] at hsum_le ⊢
  nlinarith

private lemma mul_add_one_mul_pow_le_const (W : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (M : ℕ) :
    q ^ M * (1 + (M : ℝ) * (1 - q)) ^ W ≤
      ∑ a ∈ Finset.range (W + 1), (Nat.choose W a * a.factorial : ℝ) := by
  let x : ℝ := (M : ℝ) * (1 - q)
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hq1).le
  have hq_exp : q ^ M ≤ (Real.exp x)⁻¹ := by
    have h1 : q ≤ Real.exp (-(1 - q)) := by
      have := Real.add_one_le_exp (-(1 - q))
      linarith
    have hpow : q ^ M ≤ (Real.exp (-(1 - q))) ^ M := pow_le_pow_left₀ hq0.le h1 M
    rw [← Real.exp_natCast_mul, show (M : ℝ) * -(1 - q) = -x by ring, Real.exp_neg] at hpow
    exact hpow
  have hbin : (1 + x) ^ W ≤
      (∑ a ∈ Finset.range (W + 1), (Nat.choose W a * a.factorial : ℝ)) * Real.exp x := by
    rw [add_comm 1 x, add_pow, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hxp : x ^ a ≤ (a.factorial : ℝ) * Real.exp x := by
      have hdiv := Real.pow_div_factorial_le_exp x hx0 a
      have hfac : (0 : ℝ) < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos a)
      exact (div_le_iff₀' hfac).mp hdiv
    simp only [one_pow, mul_one]
    calc
      x ^ a * (Nat.choose W a : ℝ) ≤ ((a.factorial : ℝ) * Real.exp x) * (Nat.choose W a : ℝ) :=
        mul_le_mul_of_nonneg_right hxp (Nat.cast_nonneg _)
      _ = (Nat.choose W a * a.factorial : ℝ) * Real.exp x := by ring
  calc
    q ^ M * (1 + x) ^ W ≤ (Real.exp x)⁻¹ *
        ((∑ a ∈ Finset.range (W + 1), (Nat.choose W a * a.factorial : ℝ)) * Real.exp x) :=
      mul_le_mul hq_exp hbin (pow_nonneg (by linarith) W) (by positivity)
    _ = ∑ a ∈ Finset.range (W + 1), (Nat.choose W a * a.factorial : ℝ) := by
      rw [mul_comm _ (Real.exp x), ← mul_assoc, inv_mul_cancel₀ (Real.exp_pos x).ne', one_mul]

private lemma pow_list_sum_eq_prod (l : List ℕ) (x : ℝ) :
    x ^ l.sum = ∏ i : Fin l.length, x ^ l[i] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons, pow_add, ih, Fin.prod_univ_succ]
    rfl

/-- Classical MZV limit of Bradley--Zhao $q$MZVs: for every admissible index $\mathbf{k}$,
$\lim_{q \to 1^-} (1 - q)^{\mathrm{wt}(\mathbf{k})}\,\zeta_q^{\mathrm{BZ}}(\mathbf{k}) =
\zeta(\mathbf{k})$. -/
theorem tendsto_bradleyZhaoQMZV_multipleZeta {k : List ℕ} (hk : IsAdmissible k) :
    Tendsto (fun q : ℝ ↦ (1 - q) ^ k.sum * bradleyZhaoQMZV q k)
      (𝓝[<] 1) (𝓝 (multipleZeta k)) := by
  cases k with
  | nil =>
    simp [multipleZeta_nil, bradleyZhaoQMZV_nil]
  | cons k₁ ks =>
    let r := (k₁ :: ks).length
    let W := (k₁ :: ks).sum
    let C : ℝ := ∑ a ∈ Finset.range (W + 1), (Nat.choose W a * a.factorial : ℝ)
    let F : ℝ → {m : Fin r → ℕ // StrictAnti m} → ℝ := fun q m ↦
      (1 - q) ^ W * bradleyZhaoTerm q (k₁ :: ks) m
    have hsum_cast : ∀ (q : ℝ) (m : {m : Fin r → ℕ // StrictAnti m}),
        F q m = ∏ i : Fin r, ((1 - q) ^ (k₁ :: ks)[i] *
          q ^ ((m.val i + 1) * ((k₁ :: ks)[i] - 1)) / (1 - q ^ (m.val i + 1)) ^ (k₁ :: ks)[i]) := by
      intro q m
      dsimp only [F, W]
      rw [bradleyZhaoTerm_def, pow_list_sum_eq_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      ring
    have hrew : ∀ q : ℝ, (1 - q) ^ W * bradleyZhaoQMZV q (k₁ :: ks) = ∑' m, F q m := fun q ↦ by
      rw [bradleyZhaoQMZV_def, ← tsum_mul_left]
    change Tendsto (fun q : ℝ ↦ (1 - q) ^ W * bradleyZhaoQMZV q (k₁ :: ks)) (𝓝[<] 1)
      (𝓝 (multipleZeta (k₁ :: ks)))
    simp_rw [hrew]
    let bound : {m : Fin r → ℕ // StrictAnti m} → ℝ := fun m ↦
      C * ∏ i : Fin r, 1 / ((m.val i + 1 : ℝ) ^ (k₁ :: ks)[i])
    have hbound_sum : Summable bound :=
      (summable_multipleZeta hk.pos (fun h ↦ hk.two_le_head h)).mul_left C
    have h_ev : ∀ᶠ q in 𝓝[<] (1 : ℝ), q ∈ Set.Ioo (0 : ℝ) 1 := by
      have h1 : ∀ᶠ q in 𝓝[<] (1 : ℝ), (0 : ℝ) < q :=
        nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one)
      have h2 : ∀ᶠ q in 𝓝[<] (1 : ℝ), q < 1 := eventually_nhdsWithin_of_forall fun _ hx ↦ hx
      exact h1.and h2
    have hnorm : ∀ᶠ q in 𝓝[<] (1 : ℝ), ∀ m, ‖F q m‖ ≤ bound m := by
      refine h_ev.mono fun q ⟨hq0, hq1⟩ m ↦ ?_
      have hF_nn : 0 ≤ F q m :=
        mul_nonneg (pow_nonneg (sub_pos.mpr hq1).le W) (bradleyZhaoTerm_pos hq0 hq1 _ m).le
      rw [Real.norm_of_nonneg hF_nn, hsum_cast q m]
      let M : ℕ := m.val 0 + 1
      have hM_pos : 0 < M := Nat.succ_pos _
      have h1q : 0 < 1 - q := sub_pos.mpr hq1
      have h1qM : 0 < 1 - q ^ M := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 hM_pos.ne')
      have hprod_le : (∏ i : Fin r, ((1 - q) ^ (k₁ :: ks)[i] *
            q ^ ((m.val i + 1) * ((k₁ :: ks)[i] - 1)) / (1 - q ^ (m.val i + 1)) ^ (k₁ :: ks)[i])) ≤
          q ^ M * (1 + (M : ℝ) * (1 - q)) ^ W *
            ∏ i : Fin r, 1 / ((m.val i + 1 : ℝ) ^ (k₁ :: ks)[i]) := by
        have hpow_fac : (1 + (M : ℝ) * (1 - q)) ^ W =
            ∏ i : Fin r, (1 + (M : ℝ) * (1 - q)) ^ (k₁ :: ks)[i] := by
          dsimp only [W, r]
          exact pow_list_sum_eq_prod (k₁ :: ks) _
        have hsplit : (∏ i : Fin r, ((1 - q) ^ (k₁ :: ks)[i] *
              q ^ ((m.val i + 1) * ((k₁ :: ks)[i] - 1)) /
              (1 - q ^ (m.val i + 1)) ^ (k₁ :: ks)[i])) ≤
            q ^ M * ∏ i : Fin r, ((1 + (M : ℝ) * (1 - q)) ^ (k₁ :: ks)[i] *
              (1 / ((m.val i + 1 : ℝ) ^ (k₁ :: ks)[i]))) := by
          dsimp only [r]
          change (∏ i : Fin (ks.length + 1), ((1 - q) ^ (k₁ :: ks)[i] *
              q ^ ((m.val i + 1) * ((k₁ :: ks)[i] - 1)) /
              (1 - q ^ (m.val i + 1)) ^ (k₁ :: ks)[i])) ≤
            q ^ M * ∏ i : Fin (ks.length + 1), ((1 + (M : ℝ) * (1 - q)) ^ (k₁ :: ks)[i] *
              (1 / ((m.val i + 1 : ℝ) ^ (k₁ :: ks)[i])))
          rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
          have h0 : (1 - q) ^ k₁ * q ^ (M * (k₁ - 1)) / (1 - q ^ M) ^ k₁ ≤
              q ^ M * ((1 + (M : ℝ) * (1 - q)) ^ k₁ * (1 / ((M : ℝ) ^ k₁))) := by
            have hk₁ : 2 ≤ k₁ := (isAdmissible_cons k₁ ks).mp hk |>.1
            have hqM : q ^ (M * (k₁ - 1)) ≤ q ^ M :=
              pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_mul_of_pos_right M (by omega))
            have hrat := one_sub_div_one_sub_pow_le hq0.le hq1 (m := M) hM_pos
            have hrat_pow : ((1 - q) / (1 - q ^ M)) ^ k₁ ≤
                ((1 + (M : ℝ) * (1 - q)) / (M : ℝ)) ^ k₁ :=
              pow_le_pow_left₀ (div_nonneg h1q.le h1qM.le) hrat k₁
            rw [div_pow, div_pow] at hrat_pow
            calc
              (1 - q) ^ k₁ * q ^ (M * (k₁ - 1)) / (1 - q ^ M) ^ k₁
                  = q ^ (M * (k₁ - 1)) * ((1 - q) ^ k₁ / (1 - q ^ M) ^ k₁) := by ring
              _ ≤ q ^ M * ((1 + (M : ℝ) * (1 - q)) ^ k₁ / (M : ℝ) ^ k₁) :=
                mul_le_mul hqM hrat_pow (div_nonneg (pow_nonneg h1q.le _) (pow_nonneg h1qM.le _))
                  (pow_nonneg hq0.le _)
              _ = q ^ M * ((1 + (M : ℝ) * (1 - q)) ^ k₁ * (1 / (M : ℝ) ^ k₁)) := by ring
          have hrest : ∏ i : Fin ks.length, ((1 - q) ^ ks[i] *
                q ^ ((m.val i.succ + 1) * (ks[i] - 1)) / (1 - q ^ (m.val i.succ + 1)) ^ ks[i]) ≤
              ∏ i : Fin ks.length, ((1 + (M : ℝ) * (1 - q)) ^ ks[i] *
                (1 / ((m.val i.succ + 1 : ℝ) ^ ks[i]))) := by
            refine Finset.prod_le_prod₀ (fun i _ ↦ div_nonneg
              (mul_nonneg (pow_nonneg h1q.le _) (pow_nonneg hq0.le _))
              (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)) _)) fun i _ ↦ ?_
            let mᵢ := m.val i.succ + 1
            have hmᵢ_pos : 0 < mᵢ := Nat.succ_pos _
            have h1qmᵢ : 0 < 1 - q ^ mᵢ := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 hmᵢ_pos.ne')
            have hmᵢ_le : mᵢ ≤ M := Nat.succ_le_succ (m.property (Fin.succ_pos i)).le
            have hq_le : q ^ (mᵢ * (ks[i] - 1)) ≤ 1 := pow_le_one₀ hq0.le hq1.le
            have hrat := one_sub_div_one_sub_pow_le hq0.le hq1 (m := mᵢ) hmᵢ_pos
            have hrat_le : (1 + (mᵢ : ℝ) * (1 - q)) / (mᵢ : ℝ) ≤
                (1 + (M : ℝ) * (1 - q)) / (mᵢ : ℝ) := by
              have h1q0 : 0 ≤ 1 - q := h1q.le
              have hm_cast : (mᵢ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hmᵢ_le
              gcongr
            have hrat_pow : ((1 - q) / (1 - q ^ mᵢ)) ^ ks[i] ≤
                ((1 + (M : ℝ) * (1 - q)) / (mᵢ : ℝ)) ^ ks[i] :=
              pow_le_pow_left₀ (div_nonneg h1q.le h1qmᵢ.le) (hrat.trans hrat_le) ks[i]
            rw [div_pow, div_pow] at hrat_pow
            calc
              (1 - q) ^ ks[i] * q ^ (mᵢ * (ks[i] - 1)) / (1 - q ^ mᵢ) ^ ks[i]
                  = q ^ (mᵢ * (ks[i] - 1)) * ((1 - q) ^ ks[i] / (1 - q ^ mᵢ) ^ ks[i]) := by ring
              _ ≤ 1 * ((1 + (M : ℝ) * (1 - q)) ^ ks[i] / (mᵢ : ℝ) ^ ks[i]) :=
                mul_le_mul hq_le hrat_pow
                  (div_nonneg (pow_nonneg h1q.le _) (pow_nonneg h1qmᵢ.le _)) zero_le_one
              _ = (1 + (M : ℝ) * (1 - q)) ^ ks[i] * (1 / ((m.val i.succ + 1 : ℝ) ^ ks[i])) := by
                push_cast [mᵢ]
                ring
          rw [← mul_assoc]
          refine mul_le_mul ?_ hrest (Finset.prod_nonneg fun i _ ↦ div_nonneg
            (mul_nonneg (pow_nonneg h1q.le _) (pow_nonneg hq0.le _))
            (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)) _)) (by positivity)
          have hM_cast : (m.val 0 : ℝ) + 1 = (M : ℝ) := by dsimp only [M]; push_cast; ring
          dsimp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero]
          rw [hM_cast]
          exact h0
        calc
          _ ≤ q ^ M * ∏ i : Fin r, ((1 + (M : ℝ) * (1 - q)) ^ (k₁ :: ks)[i] *
              (1 / ((m.val i + 1 : ℝ) ^ (k₁ :: ks)[i]))) := hsplit
          _ = q ^ M * (1 + (M : ℝ) * (1 - q)) ^ W *
              ∏ i : Fin r, 1 / ((m.val i + 1 : ℝ) ^ (k₁ :: ks)[i]) := by
            rw [Finset.prod_mul_distrib, ← hpow_fac, mul_assoc]
      calc
        _ ≤ q ^ M * (1 + (M : ℝ) * (1 - q)) ^ W *
            ∏ i : Fin r, 1 / ((m.val i + 1 : ℝ) ^ (k₁ :: ks)[i]) := hprod_le
        _ ≤ C * ∏ i : Fin r, 1 / ((m.val i + 1 : ℝ) ^ (k₁ :: ks)[i]) :=
          mul_le_mul_of_nonneg_right (mul_add_one_mul_pow_le_const W hq0 hq1 M)
            (Finset.prod_nonneg fun _ _ ↦ by positivity)
    have hlim : ∀ m : {m : Fin r → ℕ // StrictAnti m},
        Tendsto (fun q : ℝ ↦ F q m) (𝓝[<] 1)
          (𝓝 (∏ i : Fin r, 1 / ((m.val i + 1 : ℝ) ^ (k₁ :: ks)[i]))) := fun m ↦ by
      have hcongr : (fun q : ℝ ↦ F q m) =ᶠ[𝓝[<] (1 : ℝ)]
          fun q : ℝ ↦ ∏ i : Fin r,
            (q ^ ((m.val i + 1) * ((k₁ :: ks)[i] - 1)) *
              (1 / (∑ j ∈ Finset.range (m.val i + 1), q ^ j) ^ (k₁ :: ks)[i])) := by
        refine eventually_nhdsWithin_of_forall fun q hq ↦ ?_
        dsimp only
        rw [hsum_cast q m]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hq1 : q ≠ 1 := ne_of_lt hq
        have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
        have hgeom : 1 - q ^ (m.val i + 1) = (1 - q) * ∑ j ∈ Finset.range (m.val i + 1), q ^ j := by
          rw [mul_comm, geom_sum_mul_neg]
        rw [hgeom, mul_pow]
        field_simp [h1q]
      refine Tendsto.congr' hcongr.symm ?_
      refine tendsto_finsetProd Finset.univ fun i _ ↦ ?_
      have hid : Tendsto (fun q : ℝ ↦ q) (𝓝[<] 1) (𝓝 1) :=
        (continuous_id.tendsto 1).mono_left nhdsWithin_le_nhds
      have hsum_lim : Tendsto (fun q : ℝ ↦ ∑ j ∈ Finset.range (m.val i + 1), q ^ j)
          (𝓝[<] 1) (𝓝 ((m.val i + 1 : ℝ))) := by
        suffices h : ∀ N : ℕ, Tendsto (fun q : ℝ ↦ ∑ j ∈ Finset.range N, q ^ j)
            (𝓝[<] 1) (𝓝 (N : ℝ)) by
          simpa [Nat.cast_add, Nat.cast_one] using h (m.val i + 1)
        intro N
        induction N with
        | zero => simp
        | succ n ih =>
          simp only [Finset.sum_range_succ, Nat.cast_succ]
          exact ih.add (by simpa using hid.pow n)
      simpa using (hid.pow _).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).div (hsum_lim.pow _) (by positivity))
    rw [multipleZeta_def]
    exact tendsto_tsum_of_dominated_convergence hbound_sum hlim hnorm

end QModels

end MultipleZeta
