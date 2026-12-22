module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Finite.List
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel

/-!
# Algebraic Foundations for Schlesinger–Zudilin Multiple $q$-Zeta Values

This module develops the noncommutative and stuffle-algebraic infrastructure for
Schlesinger–Zudilin multiple $q$-zeta values over the countable alphabet
$\mathcal{U} = \{u_0, u_1, u_2, \dots\}$ indexed by $\mathbb{N}$. Unlike classical Hoffman words on
a two-letter alphabet where harmonic stuffle acts only on positive integer indices, the
Schlesinger–Zudilin stuffle product acts directly on all nonnegative letter indices $j \ge 0$
(including $u_0$), turning $\mathbb{Q}\langle \mathcal{U} \rangle$ into a commutative
$\mathbb{Q}$-algebra and restricting to the admissible subalgebra
$\mathbb{Q}\langle \mathcal{U} \rangle^\circ$ spanned by words not beginning with $u_0$.

## Main declarations

- `SchlesingerZudilin.SZWord`, `SchlesingerZudilin.szLetter`, `SchlesingerZudilin.wordLen`,
  `SchlesingerZudilin.wordDepth`, `SchlesingerZudilin.SZWordAlgebra`,
  `SchlesingerZudilin.szLetterAlg`:
  words over $\mathbb{N}$, letters $u_j$, word length and depth (count of positive letters), and the
  concatenation algebra $\mathbb{Q}\langle \mathcal{U} \rangle$.
- `SchlesingerZudilin.listStuffle`, `SchlesingerZudilin.wordStuffle`,
  `SchlesingerZudilin.stuffleMult`, `SchlesingerZudilin.szStuffle`:
  the Schlesinger–Zudilin stuffle product on lists, words, multiplicity counts, and
  $\mathbb{Q}$-bilinear lift to `SZWordAlgebra`, together with front and reverse letter recursions
  (`szStuffle_letter_mul`, `szStuffle_mul_letter`), commutativity (`szStuffle_comm`), and
  associativity (`szStuffle_assoc`).
- `SchlesingerZudilin.SZStuffleAlgebra`:
  type wrapper equipping `SZWordAlgebra` with its commutative $\mathbb{Q}$-algebra structure under
  `szStuffle`.
- `SchlesingerZudilin.IsAdmissibleSZWord`, `SchlesingerZudilin.szWordOfBlocks`,
  `SchlesingerZudilin.szBlockEquiv`, `SchlesingerZudilin.szSnoc`:
  admissible words $\mathcal{U}^{\ast,\circ}$ (not starting with $u_0$), exact block bijection with
  `List (ℕ+ × ℕ)`, canonical right-block peeling (`admissibleInit`, `admissibleLastPos`,
  `admissibleTrailingZeros`), and the admissible stuffle subalgebra
  `SchlesingerZudilin.AdmissibleSZAlgebra`.
- `SchlesingerZudilin.szDualBlocks`, `SchlesingerZudilin.szDualWord`,
  `SchlesingerZudilin.szDualSubmodule`, `SchlesingerZudilin.szDualAlg`:
  the Schlesinger–Zudilin duality involution $\tau$ on blocks, admissible words, and the admissible
  algebra, together with explicit action on low-weight generators and non-multiplicativity under the
  stuffle product.

## References

* Benjamin Brindle, *Combinatorial interpretation of the Schlesinger-Zudilin stuffle product*,
  arXiv:2409.16966 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace SchlesingerZudilin

/-! ### Section 1: Words, Letters, Length, Depth, and Concatenation Algebra -/

section WordsAndConcatenation

/-- Words in the Schlesinger–Zudilin alphabet $\mathcal{U} = \{u_0, u_1, u_2, \dots\}$,
represented as `FreeMonoid ℕ`. -/
abbrev SZWord : Type := FreeMonoid ℕ

/-- Decidable equality on `SZWord` inherited from `List ℕ`. -/
scoped instance instDecidableEqSZWord : DecidableEq SZWord := fun u v ↦
  decidable_of_iff (u.toList = v.toList) FreeMonoid.toListEquiv.injective.eq_iff

/-- The letter $u_j \in \mathcal{U}^*$ for $j \in \mathbb{N}$. -/
def szLetter (j : ℕ) : SZWord := FreeMonoid.of j

lemma szLetter_def (j : ℕ) : szLetter j = FreeMonoid.of j := rfl

@[simp, grind =]
lemma toList_szLetter (j : ℕ) : (szLetter j).toList = [j] := rfl

lemma szLetter_injective : Function.Injective szLetter := fun _ _ h ↦ by
  simpa using congr_arg FreeMonoid.toList h

@[simp]
lemma szLetter_inj {i j : ℕ} : szLetter i = szLetter j ↔ i = j :=
  szLetter_injective.eq_iff

lemma szLetter_ne_one (j : ℕ) : szLetter j ≠ 1 :=
  FreeMonoid.of_ne_one j

lemma toList_szLetter_pow (j n : ℕ) : (szLetter j ^ n).toList = List.replicate n j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', FreeMonoid.toList_mul, toList_szLetter, ih, List.replicate_succ]; rfl

/-- The length $|w|$ of a Schlesinger–Zudilin word (total number of letters, including $u_0$). -/
def wordLen (w : SZWord) : ℕ := w.toList.length

lemma wordLen_def (w : SZWord) : wordLen w = w.toList.length := rfl

@[simp] lemma wordLen_one : wordLen 1 = 0 := rfl

@[simp] lemma wordLen_szLetter (j : ℕ) : wordLen (szLetter j) = 1 := rfl

@[simp]
lemma wordLen_mul (u v : SZWord) : wordLen (u * v) = wordLen u + wordLen v := by
  simp [wordLen_def]

@[simp]
lemma wordLen_pow (w : SZWord) (n : ℕ) : wordLen (w ^ n) = n * wordLen w := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, wordLen_mul, ih, Nat.succ_mul]

lemma wordLen_eq_zero_iff {w : SZWord} : wordLen w = 0 ↔ w = 1 := by
  rw [wordLen_def, List.length_eq_zero_iff]
  exact ⟨fun h ↦ FreeMonoid.toListEquiv.injective h, fun h ↦ by simp [h]⟩

/-- The depth of a Schlesinger–Zudilin word, counting letters $u_j$ with $j \ne 0$. -/
def wordDepth (w : SZWord) : ℕ := (w.toList.filter (· ≠ 0)).length

lemma wordDepth_def (w : SZWord) : wordDepth w = (w.toList.filter (· ≠ 0)).length := rfl

@[simp] lemma wordDepth_one : wordDepth 1 = 0 := rfl

@[simp]
lemma wordDepth_szLetter (j : ℕ) : wordDepth (szLetter j) = if j = 0 then 0 else 1 := by
  by_cases hj : j = 0 <;> simp [wordDepth_def, hj]

lemma wordDepth_szLetter_of_pos {j : ℕ} (hj : 0 < j) : wordDepth (szLetter j) = 1 := by
  rw [wordDepth_szLetter, ite_eq_right hj.ne']

@[simp]
lemma wordDepth_mul (u v : SZWord) : wordDepth (u * v) = wordDepth u + wordDepth v := by
  simp [wordDepth_def, List.filter_append]

@[simp]
lemma wordDepth_szLetter_zero_pow (n : ℕ) : wordDepth (szLetter 0 ^ n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, wordDepth_mul, ih]; simp

/-- The noncommutative polynomial algebra $\mathbb{Q}\langle \mathcal{U} \rangle$ over $\mathbb{Q}$
with concatenation multiplication. -/
abbrev SZWordAlgebra : Type := MonoidAlgebra ℚ SZWord

/-- The algebra generator $u_j \in \mathbb{Q}\langle \mathcal{U} \rangle$ for $j \in \mathbb{N}$. -/
noncomputable def szLetterAlg (j : ℕ) : SZWordAlgebra := MonoidAlgebra.single (szLetter j) 1

lemma szLetterAlg_def (j : ℕ) : szLetterAlg j = MonoidAlgebra.single (szLetter j) 1 := rfl

lemma szLetterAlg_pow_eq_single (j n : ℕ) :
    szLetterAlg j ^ n = MonoidAlgebra.single (szLetter j ^ n) 1 := by
  rw [szLetterAlg_def, MonoidAlgebra.single_pow, one_pow]

lemma szLetterAlg_pow_zero_eq_single (n : ℕ) :
    szLetterAlg 0 ^ n = MonoidAlgebra.single (szLetter 0 ^ n) 1 :=
  szLetterAlg_pow_eq_single 0 n

end WordsAndConcatenation

/-! ### Section 2: Schlesinger–Zudilin Stuffle Product and Commutative Algebra -/

section StuffleProduct

/-- Helper lifting a map on `SZWord` to a $\mathbb{Q}$-linear map on `SZWordAlgebra`. -/
noncomputable def szLinearLift {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : SZWord → V) : SZWordAlgebra →ₗ[ℚ] V :=
  (Finsupp.linearCombination ℚ f).comp (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

@[simp]
lemma szLinearLift_single {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : SZWord → V) (w : SZWord) (c : ℚ) :
    szLinearLift f (MonoidAlgebra.single w c) = c • f w := by
  change Finsupp.linearCombination ℚ f (MonoidAlgebra.single w c).coeff = c • f w
  rw [MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]

/-- Helper lifting a binary map on `SZWord` to a $\mathbb{Q}$-bilinear map on `SZWordAlgebra`. -/
noncomputable def szBilinearLift {V : Type*} [AddCommGroup V] [Module ℚ V]
    (B : SZWord → SZWord → V) :
    SZWordAlgebra →ₗ[ℚ] SZWordAlgebra →ₗ[ℚ] V :=
  szLinearLift fun u ↦ szLinearLift fun v ↦ B u v

@[simp]
lemma szBilinearLift_single {V : Type*} [AddCommGroup V] [Module ℚ V]
    (B : SZWord → SZWord → V) (u v : SZWord) (c d : ℚ) :
    szBilinearLift B (MonoidAlgebra.single u c) (MonoidAlgebra.single v d) =
      (c * d) • B u v := by
  rw [szBilinearLift, szLinearLift_single, LinearMap.smul_apply,
    szLinearLift_single, smul_smul]

private lemma szLinear_eq_of_single {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L₁ L₂ : SZWordAlgebra →ₗ[ℚ] V}
    (h : ∀ u, L₁ (MonoidAlgebra.single u 1) = L₂ (MonoidAlgebra.single u 1)) : L₁ = L₂ := by
  ext u; exact h u

private lemma szBilinear_eq_of_single {V : Type*} [AddCommGroup V] [Module ℚ V]
    {B₁ B₂ : SZWordAlgebra →ₗ[ℚ] SZWordAlgebra →ₗ[ℚ] V}
    (h : ∀ u v, B₁ (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1) =
      B₂ (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1)) : B₁ = B₂ :=
  szLinear_eq_of_single fun u ↦ szLinear_eq_of_single fun v ↦ h u v

private lemma list_mul_sum {R : Type*} [Semiring R] (r : R) (L : List R) :
    r * L.sum = (L.map (r * ·)).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [mul_add, ih]

/-- List-level Schlesinger–Zudilin stuffle product on `List ℕ` (including index `0`), returning the
list of all stuffled index lists with multiplicities. -/
def listStuffle : List ℕ → List ℕ → List (List ℕ)
  | [], v => [v]
  | a :: u, [] => [a :: u]
  | a :: u, b :: v =>
      (listStuffle u (b :: v)).map (a :: ·) ++
        (listStuffle (a :: u) v).map (b :: ·) ++
        (listStuffle u v).map ((a + b) :: ·)

@[simp]
lemma listStuffle_nil_left (v : List ℕ) : listStuffle [] v = [v] := by
  unfold listStuffle; rfl

@[simp]
lemma listStuffle_nil_right (u : List ℕ) : listStuffle u [] = [u] := by
  cases u <;> (unfold listStuffle; rfl)

@[simp]
lemma listStuffle_cons_cons (a b : ℕ) (u v : List ℕ) :
    listStuffle (a :: u) (b :: v) =
      (listStuffle u (b :: v)).map (a :: ·) ++
        (listStuffle (a :: u) v).map (b :: ·) ++
        (listStuffle u v).map ((a + b) :: ·) := by
  conv_lhs => unfold listStuffle

private lemma listStuffle_perm (u v : List ℕ) :
    List.Perm (listStuffle u v) (listStuffle v u) := by
  induction u generalizing v with
  | nil => simp
  | cons a u ihu =>
    induction v with
    | nil => simp
    | cons b v ihv =>
      rw [listStuffle_cons_cons, listStuffle_cons_cons, add_comm a b]
      exact ((List.perm_append_comm).trans
        ((ihv.map (b :: ·)).append ((ihu (b :: v)).map (a :: ·)))).append
        ((ihu v).map ((b + a) :: ·))

/-- Word-level Schlesinger–Zudilin stuffle product of two words in `SZWord`, returning the list of
all stuffled words with multiplicities. -/
def wordStuffle (w₁ w₂ : SZWord) : List SZWord :=
  (listStuffle w₁.toList w₂.toList).map FreeMonoid.ofList

lemma wordStuffle_def (w₁ w₂ : SZWord) :
    wordStuffle w₁ w₂ = (listStuffle w₁.toList w₂.toList).map FreeMonoid.ofList := rfl

@[simp]
lemma wordStuffle_one_left (w : SZWord) : wordStuffle 1 w = [w] := by
  simp [wordStuffle]

@[simp]
lemma wordStuffle_one_right (w : SZWord) : wordStuffle w 1 = [w] := by
  simp [wordStuffle]

@[simp]
lemma wordStuffle_szLetter_mul (j₁ j₂ : ℕ) (w₁ w₂ : SZWord) :
    wordStuffle (szLetter j₁ * w₁) (szLetter j₂ * w₂) =
      (wordStuffle w₁ (szLetter j₂ * w₂)).map (szLetter j₁ * ·) ++
        (wordStuffle (szLetter j₁ * w₁) w₂).map (szLetter j₂ * ·) ++
        (wordStuffle w₁ w₂).map (szLetter (j₁ + j₂) * ·) := by
  simp [wordStuffle, szLetter_def, List.map_map, Function.comp_def, FreeMonoid.ofList_cons]

private lemma wordStuffle_perm (w₁ w₂ : SZWord) :
    List.Perm (wordStuffle w₁ w₂) (wordStuffle w₂ w₁) :=
  (listStuffle_perm w₁.toList w₂.toList).map FreeMonoid.ofList

/-- Multiplicity of `w` in the Schlesinger–Zudilin stuffle of `w₁` and `w₂`. -/
def stuffleMult (w₁ w₂ w : SZWord) : ℕ :=
  (wordStuffle w₁ w₂).count w

lemma stuffleMult_def (w₁ w₂ w : SZWord) :
    stuffleMult w₁ w₂ w = (wordStuffle w₁ w₂).count w := rfl

@[simp]
lemma stuffleMult_one_left (w₂ w : SZWord) :
    stuffleMult 1 w₂ w = if w = w₂ then 1 else 0 := by
  rw [stuffleMult_def, wordStuffle_one_left, List.count_cons, List.count_nil, zero_add]
  by_cases h : w = w₂
  · subst h; simp
  · simp [h, Ne.symm h]

@[simp]
lemma stuffleMult_one_right (w₁ w : SZWord) :
    stuffleMult w₁ 1 w = if w = w₁ then 1 else 0 := by
  rw [stuffleMult_def, wordStuffle_one_right, List.count_cons, List.count_nil, zero_add]
  by_cases h : w = w₁
  · subst h; simp
  · simp [h, Ne.symm h]

lemma stuffleMult_comm (w₁ w₂ w : SZWord) :
    stuffleMult w₁ w₂ w = stuffleMult w₂ w₁ w :=
  (wordStuffle_perm w₁ w₂).count_eq w

lemma finite_support_stuffleMult (w₁ w₂ : SZWord) :
    {w : SZWord | stuffleMult w₁ w₂ w ≠ 0}.Finite := by
  refine (wordStuffle w₁ w₂).toFinset.finite_toSet.subset fun w hw ↦ ?_
  rw [Finset.mem_coe, List.mem_toFinset, ← List.count_pos_iff]
  exact Nat.pos_of_ne_zero hw

/-- The $\mathbb{Q}$-bilinear Schlesinger–Zudilin stuffle product
$\mathbin{*} : \mathbb{Q}\langle \mathcal{U} \rangle \to \mathbb{Q}\langle \mathcal{U} \rangle \to
\mathbb{Q}\langle \mathcal{U} \rangle$. -/
noncomputable def szStuffle : SZWordAlgebra →ₗ[ℚ] SZWordAlgebra →ₗ[ℚ] SZWordAlgebra :=
  szBilinearLift fun u v ↦
    ((wordStuffle u v).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum

@[simp, grind =]
lemma szStuffle_single (u v : SZWord) (c d : ℚ) :
    szStuffle (MonoidAlgebra.single u c) (MonoidAlgebra.single v d) =
      (c * d) • ((wordStuffle u v).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum :=
  szBilinearLift_single _ u v c d

private lemma coeff_list_sum_single (L : List SZWord) (w : SZWord) :
    ((L.map fun u ↦ MonoidAlgebra.single u (1 : ℚ)).sum).coeff w = (L.count w : ℚ) := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, MonoidAlgebra.coeff_add, add_apply, ih,
      List.count_cons, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : a = w
    · subst h; simp [add_comm]
    · have hne : (a == w) = false := beq_false_of_ne h
      simp [Ne.symm h, hne]

lemma coeff_szStuffle_single (w₁ w₂ w : SZWord) :
    (szStuffle (MonoidAlgebra.single w₁ 1) (MonoidAlgebra.single w₂ 1)).coeff w =
      (stuffleMult w₁ w₂ w : ℚ) := by
  rw [szStuffle_single, mul_one, one_smul, coeff_list_sum_single, stuffleMult_def]

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (g : ι → SZWordAlgebra) (w : SZWord) :
    (∑ i ∈ s, g i).coeff w = ∑ i ∈ s, (g i).coeff w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.coeff_add, add_apply, ih]

lemma szStuffle_single_eq_sum_stuffleMult (w₁ w₂ : SZWord) :
    szStuffle (MonoidAlgebra.single w₁ 1) (MonoidAlgebra.single w₂ 1) =
      ∑ w ∈ (wordStuffle w₁ w₂).toFinset, (stuffleMult w₁ w₂ w : ℚ) • MonoidAlgebra.single w 1 := by
  apply (MonoidAlgebra.coeffLinearEquiv ℚ).injective
  ext w
  change (szStuffle (MonoidAlgebra.single w₁ 1) (MonoidAlgebra.single w₂ 1)).coeff w =
    (∑ u ∈ (wordStuffle w₁ w₂).toFinset,
      (stuffleMult w₁ w₂ u : ℚ) • MonoidAlgebra.single u 1).coeff w
  rw [coeff_szStuffle_single, coeff_finset_sum]
  by_cases hw : w ∈ (wordStuffle w₁ w₂).toFinset
  · rw [Finset.sum_eq_single w]
    · simp [MonoidAlgebra.smul_single]
    · intro u _ huw
      simp [MonoidAlgebra.smul_single, MonoidAlgebra.coeff_single, huw]
    · intro hnot; exact absurd hw hnot
  · have hzero : stuffleMult w₁ w₂ w = 0 := by
      rw [stuffleMult_def, List.count_eq_zero]
      rwa [List.mem_toFinset] at hw
    rw [hzero, Nat.cast_zero, eq_comm]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have huw : u ≠ w := fun heq ↦ hw (heq ▸ hu)
    simp [MonoidAlgebra.smul_single, MonoidAlgebra.coeff_single, huw]

@[simp]
lemma szStuffle_one_left (f : SZWordAlgebra) : szStuffle 1 f = f :=
  LinearMap.congr_fun (szLinear_eq_of_single (L₁ := szStuffle 1) (L₂ := LinearMap.id)
    fun v ↦ by change szStuffle (MonoidAlgebra.single 1 1) _ = _; simp) f

@[simp]
lemma szStuffle_one_right (f : SZWordAlgebra) : szStuffle f 1 = f :=
  LinearMap.congr_fun (szLinear_eq_of_single (L₁ := szStuffle.flip 1) (L₂ := LinearMap.id)
    fun u ↦ by change szStuffle _ (MonoidAlgebra.single 1 1) = _; simp) f

/-- Commutativity of the Schlesinger–Zudilin stuffle product on `SZWordAlgebra`. -/
theorem szStuffle_comm (f g : SZWordAlgebra) : szStuffle f g = szStuffle g f :=
  LinearMap.congr_fun (LinearMap.congr_fun (szBilinear_eq_of_single (B₂ := szStuffle.flip)
    fun u v ↦ by
      simp only [LinearMap.flip_apply, szStuffle_single, mul_one, one_smul]
      exact ((wordStuffle_perm u v).map
        fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum_eq) f) g

lemma szStuffle_letter_mul_single (j₁ j₂ : ℕ) (w₁ w₂ : SZWord) :
    szStuffle (MonoidAlgebra.single (szLetter j₁ * w₁) 1)
        (MonoidAlgebra.single (szLetter j₂ * w₂) 1) =
      szLetterAlg j₁ * szStuffle (MonoidAlgebra.single w₁ 1)
          (MonoidAlgebra.single (szLetter j₂ * w₂) 1) +
        szLetterAlg j₂ * szStuffle (MonoidAlgebra.single (szLetter j₁ * w₁) 1)
          (MonoidAlgebra.single w₂ 1) +
        szLetterAlg (j₁ + j₂) * szStuffle (MonoidAlgebra.single w₁ 1)
          (MonoidAlgebra.single w₂ 1) := by
  simp only [szStuffle_single, mul_one, one_smul, wordStuffle_szLetter_mul, List.map_append,
    List.sum_append]
  congr 1
  · congr 1 <;>
      (rw [list_mul_sum, List.map_map, List.map_map]; congr 1
       exact List.map_congr_left fun w _ ↦ by
         simp [szLetterAlg_def, MonoidAlgebra.single_mul_single])
  · rw [list_mul_sum, List.map_map, List.map_map]; congr 1
    exact List.map_congr_left fun w _ ↦ by
      simp [szLetterAlg_def, MonoidAlgebra.single_mul_single]

/-- Front letter recursion for the Schlesinger–Zudilin stuffle product:
$(u_{j_1} f) * (u_{j_2} g) = u_{j_1}(f * u_{j_2} g) + u_{j_2}(u_{j_1} f * g) +
u_{j_1 + j_2}(f * g)$. -/
theorem szStuffle_letter_mul (j₁ j₂ : ℕ) (f g : SZWordAlgebra) :
    szStuffle (szLetterAlg j₁ * f) (szLetterAlg j₂ * g) =
      szLetterAlg j₁ * szStuffle f (szLetterAlg j₂ * g) +
        szLetterAlg j₂ * szStuffle (szLetterAlg j₁ * f) g +
        szLetterAlg (j₁ + j₂) * szStuffle f g := by
  let L₁ := LinearMap.mulLeft ℚ (szLetterAlg j₁)
  let L₂ := LinearMap.mulLeft ℚ (szLetterAlg j₂)
  let L₁₂ := LinearMap.mulLeft ℚ (szLetterAlg (j₁ + j₂))
  refine LinearMap.congr_fun (szLinear_eq_of_single
    (L₁ := (szStuffle (szLetterAlg j₁ * f)).comp L₂)
    (L₂ := L₁.comp ((szStuffle f).comp L₂) + L₂.comp (szStuffle (szLetterAlg j₁ * f)) +
      L₁₂.comp (szStuffle f)) fun w₂ ↦ ?_) g
  refine LinearMap.congr_fun (szLinear_eq_of_single
    (L₁ := (szStuffle.flip (L₂ (MonoidAlgebra.single w₂ 1))).comp L₁)
    (L₂ := L₁.comp (szStuffle.flip (L₂ (MonoidAlgebra.single w₂ 1))) +
      L₂.comp ((szStuffle.flip (MonoidAlgebra.single w₂ 1)).comp L₁) +
      L₁₂.comp (szStuffle.flip (MonoidAlgebra.single w₂ 1))) fun w₁ ↦ ?_) f
  dsimp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.flip_apply, L₁, L₂, L₁₂,
    LinearMap.mulLeft_apply]
  rw [szLetterAlg_def j₁, szLetterAlg_def j₂, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, one_mul, ← szLetterAlg_def j₁, ← szLetterAlg_def j₂]
  exact szStuffle_letter_mul_single j₁ j₂ w₁ w₂

private lemma szStuffle_mul_letter_one_left (j₁ j₂ : ℕ) (w₂ : SZWord) :
    szStuffle (szLetterAlg j₁) (MonoidAlgebra.single w₂ 1 * szLetterAlg j₂) =
      szStuffle 1 (MonoidAlgebra.single w₂ 1 * szLetterAlg j₂) * szLetterAlg j₁ +
        szStuffle (szLetterAlg j₁) (MonoidAlgebra.single w₂ 1) * szLetterAlg j₂ +
        szStuffle 1 (MonoidAlgebra.single w₂ 1) * szLetterAlg (j₁ + j₂) := by
  induction w₂ using FreeMonoid.inductionOn' with
  | one =>
    change szStuffle (szLetterAlg j₁) (1 * szLetterAlg j₂) =
      szStuffle 1 (1 * szLetterAlg j₂) * szLetterAlg j₁ +
        szStuffle (szLetterAlg j₁) 1 * szLetterAlg j₂ +
        szStuffle 1 1 * szLetterAlg (j₁ + j₂)
    have h := szStuffle_letter_mul j₁ j₂ 1 1
    simp only [mul_one, one_mul, szStuffle_one_left, szStuffle_one_right] at h ⊢
    rw [h]; abel
  | of_mul b w₂ ih =>
    have hb : MonoidAlgebra.single (FreeMonoid.of b * w₂) (1 : ℚ) =
        szLetterAlg b * MonoidAlgebra.single w₂ 1 := by
      simp [szLetterAlg_def, szLetter_def, MonoidAlgebra.single_mul_single]
    rw [hb, mul_assoc, szStuffle_one_left, szStuffle_one_left]
    conv_lhs =>
      rw [← mul_one (szLetterAlg j₁), szStuffle_letter_mul j₁ b 1 _, mul_one, szStuffle_one_left,
        ih, szStuffle_one_left, szStuffle_one_left]
      simp only [mul_add, mul_assoc]
    conv_rhs =>
      rw [← mul_one (szLetterAlg j₁), szStuffle_letter_mul j₁ b 1 (MonoidAlgebra.single w₂ 1),
        mul_one, szStuffle_one_left, szStuffle_one_left]
      simp only [add_mul, mul_assoc]
    rw [add_comm j₁ b]; abel

lemma szStuffle_mul_letter_single (j₁ j₂ : ℕ) (w₁ w₂ : SZWord) :
    szStuffle (MonoidAlgebra.single (w₁ * szLetter j₁) 1)
        (MonoidAlgebra.single (w₂ * szLetter j₂) 1) =
      szStuffle (MonoidAlgebra.single w₁ 1)
          (MonoidAlgebra.single (w₂ * szLetter j₂) 1) * szLetterAlg j₁ +
        szStuffle (MonoidAlgebra.single (w₁ * szLetter j₁) 1)
          (MonoidAlgebra.single w₂ 1) * szLetterAlg j₂ +
        szStuffle (MonoidAlgebra.single w₁ 1)
          (MonoidAlgebra.single w₂ 1) * szLetterAlg (j₁ + j₂) := by
  have hrw (u : SZWord) (j : ℕ) :
      MonoidAlgebra.single (u * szLetter j) (1 : ℚ) =
        MonoidAlgebra.single u 1 * szLetterAlg j := by
    simp [szLetterAlg_def, MonoidAlgebra.single_mul_single]
  simp only [hrw]
  induction w₁ using FreeMonoid.inductionOn' generalizing w₂ with
  | one =>
    change szStuffle (1 * szLetterAlg j₁) _ =
      szStuffle 1 _ * szLetterAlg j₁ + szStuffle (1 * szLetterAlg j₁) _ * szLetterAlg j₂ +
        szStuffle 1 _ * szLetterAlg (j₁ + j₂)
    rw [one_mul]
    exact szStuffle_mul_letter_one_left j₁ j₂ w₂
  | of_mul a w₁ ihu =>
    induction w₂ using FreeMonoid.inductionOn' with
    | one =>
      change szStuffle _ (1 * szLetterAlg j₂) =
        szStuffle _ (1 * szLetterAlg j₂) * szLetterAlg j₁ +
          szStuffle _ 1 * szLetterAlg j₂ + szStuffle _ 1 * szLetterAlg (j₁ + j₂)
      rw [one_mul, szStuffle_comm, szStuffle_mul_letter_one_left j₂ j₁ (FreeMonoid.of a * w₁),
        szStuffle_comm (szLetterAlg j₂), szStuffle_one_left, szStuffle_one_left,
        szStuffle_one_right, szStuffle_one_right, add_comm j₂ j₁]
      abel
    | of_mul b w₂ ihv =>
      have ha : MonoidAlgebra.single (FreeMonoid.of a * w₁) (1 : ℚ) =
          szLetterAlg a * MonoidAlgebra.single w₁ 1 := by
        simp [szLetterAlg_def, szLetter_def, MonoidAlgebra.single_mul_single]
      have hb : MonoidAlgebra.single (FreeMonoid.of b * w₂) (1 : ℚ) =
          szLetterAlg b * MonoidAlgebra.single w₂ 1 := by
        simp [szLetterAlg_def, szLetter_def, MonoidAlgebra.single_mul_single]
      have ih1 := ihu (FreeMonoid.of b * w₂)
      rw [hb] at ih1
      have ih2 := ihv
      rw [ha] at ih2
      have ih3 := ihu w₂
      rw [ha, hb, mul_assoc (szLetterAlg a), mul_assoc (szLetterAlg b)]
      rw [mul_assoc (szLetterAlg b)] at ih1
      rw [mul_assoc (szLetterAlg a)] at ih2
      conv_lhs =>
        rw [szStuffle_letter_mul, ih1, ih2, ih3]
        simp only [mul_add, mul_assoc]
      conv_rhs =>
        rw [szStuffle_letter_mul, szStuffle_letter_mul, szStuffle_letter_mul]
        simp only [add_mul, mul_assoc]
      abel

/-- Reverse (right-letter) recursion for the Schlesinger–Zudilin stuffle product:
$(f u_{j_1}) * (g u_{j_2}) = (f * g u_{j_2}) u_{j_1} + (f u_{j_1} * g) u_{j_2} +
(f * g) u_{j_1 + j_2}$. -/
theorem szStuffle_mul_letter (j₁ j₂ : ℕ) (f g : SZWordAlgebra) :
    szStuffle (f * szLetterAlg j₁) (g * szLetterAlg j₂) =
      szStuffle f (g * szLetterAlg j₂) * szLetterAlg j₁ +
        szStuffle (f * szLetterAlg j₁) g * szLetterAlg j₂ +
        szStuffle f g * szLetterAlg (j₁ + j₂) := by
  let R₁ := LinearMap.mulRight ℚ (szLetterAlg j₁)
  let R₂ := LinearMap.mulRight ℚ (szLetterAlg j₂)
  let R₁₂ := LinearMap.mulRight ℚ (szLetterAlg (j₁ + j₂))
  refine LinearMap.congr_fun (szLinear_eq_of_single
    (L₁ := (szStuffle (f * szLetterAlg j₁)).comp R₂)
    (L₂ := R₁.comp ((szStuffle f).comp R₂) + R₂.comp (szStuffle (f * szLetterAlg j₁)) +
      R₁₂.comp (szStuffle f)) fun w₂ ↦ ?_) g
  refine LinearMap.congr_fun (szLinear_eq_of_single
    (L₁ := (szStuffle.flip (R₂ (MonoidAlgebra.single w₂ 1))).comp R₁)
    (L₂ := R₁.comp (szStuffle.flip (R₂ (MonoidAlgebra.single w₂ 1))) +
      R₂.comp ((szStuffle.flip (MonoidAlgebra.single w₂ 1)).comp R₁) +
      R₁₂.comp (szStuffle.flip (MonoidAlgebra.single w₂ 1))) fun w₁ ↦ ?_) f
  dsimp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.flip_apply, R₁, R₂, R₁₂,
    LinearMap.mulRight_apply]
  rw [szLetterAlg_def j₁, szLetterAlg_def j₂, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, one_mul, ← szLetterAlg_def j₁, ← szLetterAlg_def j₂]
  exact szStuffle_mul_letter_single j₁ j₂ w₁ w₂

private lemma szStuffle_assoc_single (u v w : SZWord) :
    szStuffle (szStuffle (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1))
        (MonoidAlgebra.single w 1) =
      szStuffle (MonoidAlgebra.single u 1)
        (szStuffle (MonoidAlgebra.single v 1) (MonoidAlgebra.single w 1)) := by
  induction u using FreeMonoid.inductionOn' generalizing v w with
  | one => change szStuffle (szStuffle 1 _) _ = szStuffle 1 _; simp
  | of_mul a u ihu =>
    induction v using FreeMonoid.inductionOn' generalizing w with
    | one =>
      change szStuffle (szStuffle _ 1) _ = szStuffle _ (szStuffle 1 _); simp
    | of_mul b v ihv =>
      induction w using FreeMonoid.inductionOn' with
      | one =>
        change szStuffle _ 1 = szStuffle _ (szStuffle _ 1); simp
      | of_mul c w ihw =>
        have hrw (j : ℕ) (z : SZWord) :
            MonoidAlgebra.single (FreeMonoid.of j * z) (1 : ℚ) =
              szLetterAlg j * MonoidAlgebra.single z 1 := by
          simp [szLetterAlg_def, szLetter_def, MonoidAlgebra.single_mul_single]
        have hau := congrArg (szLetterAlg a * ·)
          (ihu (FreeMonoid.of b * v) (FreeMonoid.of c * w))
        rw [hrw b v, hrw c w] at hau
        conv_rhs at hau => rw [szStuffle_letter_mul, map_add, map_add, mul_add, mul_add]
        have hcw := congrArg (szLetterAlg c * ·) ihw
        rw [hrw a u, hrw b v] at hcw
        conv_lhs at hcw =>
          rw [szStuffle_letter_mul, LinearMap.map_add₂, LinearMap.map_add₂, mul_add, mul_add]
        have ihu_bw := ihu (FreeMonoid.of b * v) w
        rw [hrw b v] at ihu_bw
        have ihu_cw := ihu v (FreeMonoid.of c * w)
        rw [hrw c w] at ihu_cw
        have ihv_cw := ihv (FreeMonoid.of c * w)
        rw [hrw c w] at ihv_cw
        have ihv_w := ihv w
        rw [hrw a u] at ihv_cw ihv_w
        rw [hrw a u, hrw b v, hrw c w]
        conv_lhs =>
          rw [szStuffle_letter_mul, LinearMap.map_add₂, LinearMap.map_add₂,
            szStuffle_letter_mul, szStuffle_letter_mul, szStuffle_letter_mul,
            hau, ihu_bw, ihu_cw, ihu v w, ihv_cw, ihv_w, add_assoc a b c]
        conv_rhs =>
          rw [szStuffle_letter_mul, map_add, map_add,
            szStuffle_letter_mul, szStuffle_letter_mul, szStuffle_letter_mul, ← hcw]
        abel

/-- Associativity of the Schlesinger–Zudilin stuffle product on `SZWordAlgebra`. -/
theorem szStuffle_assoc (f g h : SZWordAlgebra) :
    szStuffle (szStuffle f g) h = szStuffle f (szStuffle g h) := by
  refine LinearMap.congr_fun (szLinear_eq_of_single
    (L₁ := (szStuffle.flip h).comp (szStuffle f))
    (L₂ := (szStuffle f).comp (szStuffle.flip h)) fun v ↦ ?_) g
  refine LinearMap.congr_fun (szLinear_eq_of_single
    (L₁ := (szStuffle.flip h).comp (szStuffle.flip (MonoidAlgebra.single v 1)))
    (L₂ := szStuffle.flip (szStuffle (MonoidAlgebra.single v 1) h)) fun u ↦ ?_) f
  refine LinearMap.congr_fun (szLinear_eq_of_single
    (L₁ := szStuffle (szStuffle (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1)))
    (L₂ := (szStuffle (MonoidAlgebra.single u 1)).comp
      (szStuffle (MonoidAlgebra.single v 1))) fun w ↦ ?_) h
  exact szStuffle_assoc_single u v w

/-- Type wrapper around `SZWordAlgebra` equipping $\mathbb{Q}\langle \mathcal{U} \rangle$ with its
commutative $\mathbb{Q}$-algebra structure under the Schlesinger–Zudilin stuffle product
`szStuffle`. -/
@[ext]
structure SZStuffleAlgebra where
  /-- Wrap an element of `SZWordAlgebra` into `SZStuffleAlgebra`. -/
  ofRaw ::
  /-- Underlying element of the concatenation algebra `SZWordAlgebra`. -/
  toRaw : SZWordAlgebra

namespace SZStuffleAlgebra

@[simp] lemma toRaw_ofRaw (f : SZWordAlgebra) : (ofRaw f).toRaw = f := rfl

@[simp] lemma ofRaw_toRaw (x : SZStuffleAlgebra) : ofRaw x.toRaw = x := rfl

/-- Zero element of `SZStuffleAlgebra`. -/
noncomputable instance instZero : Zero SZStuffleAlgebra := ⟨ofRaw 0⟩

/-- Multiplicative identity of `SZStuffleAlgebra` (the empty word `1`). -/
noncomputable instance instOne : One SZStuffleAlgebra := ⟨ofRaw 1⟩

/-- Addition on `SZStuffleAlgebra`. -/
noncomputable instance instAdd : Add SZStuffleAlgebra := ⟨fun x y ↦ ofRaw (x.toRaw + y.toRaw)⟩

/-- Negation on `SZStuffleAlgebra`. -/
noncomputable instance instNeg : Neg SZStuffleAlgebra := ⟨fun x ↦ ofRaw (-x.toRaw)⟩

/-- Subtraction on `SZStuffleAlgebra`. -/
noncomputable instance instSub : Sub SZStuffleAlgebra := ⟨fun x y ↦ ofRaw (x.toRaw - y.toRaw)⟩

/-- Multiplication on `SZStuffleAlgebra`, given by `szStuffle`. -/
noncomputable instance instMul : Mul SZStuffleAlgebra :=
  ⟨fun x y ↦ ofRaw (szStuffle x.toRaw y.toRaw)⟩

/-- Scalar multiplication by `ℕ` on `SZStuffleAlgebra`. -/
noncomputable instance instSMulNat : SMul ℕ SZStuffleAlgebra := ⟨fun n x ↦ ofRaw (n • x.toRaw)⟩

/-- Scalar multiplication by `ℤ` on `SZStuffleAlgebra`. -/
noncomputable instance instSMulInt : SMul ℤ SZStuffleAlgebra := ⟨fun z x ↦ ofRaw (z • x.toRaw)⟩

/-- Scalar multiplication by `ℚ` on `SZStuffleAlgebra`. -/
noncomputable instance instSMulRat : SMul ℚ SZStuffleAlgebra := ⟨fun q x ↦ ofRaw (q • x.toRaw)⟩

/-- Natural-number cast into `SZStuffleAlgebra`. -/
noncomputable instance instNatCast : NatCast SZStuffleAlgebra := ⟨fun n ↦ ofRaw n⟩

/-- Integer cast into `SZStuffleAlgebra`. -/
noncomputable instance instIntCast : IntCast SZStuffleAlgebra := ⟨fun z ↦ ofRaw z⟩

@[simp] lemma toRaw_zero : (0 : SZStuffleAlgebra).toRaw = 0 := rfl

@[simp] lemma toRaw_one : (1 : SZStuffleAlgebra).toRaw = 1 := rfl

@[simp] lemma toRaw_add (x y : SZStuffleAlgebra) : (x + y).toRaw = x.toRaw + y.toRaw := rfl

@[simp] lemma toRaw_neg (x : SZStuffleAlgebra) : (-x).toRaw = -x.toRaw := rfl

@[simp] lemma toRaw_sub (x y : SZStuffleAlgebra) : (x - y).toRaw = x.toRaw - y.toRaw := rfl

@[simp] lemma toRaw_mul (x y : SZStuffleAlgebra) : (x * y).toRaw = szStuffle x.toRaw y.toRaw := rfl

@[simp] lemma toRaw_smul (q : ℚ) (x : SZStuffleAlgebra) : (q • x).toRaw = q • x.toRaw := rfl

/-- Commutative ring structure on `SZStuffleAlgebra` with multiplication given by `szStuffle`. -/
noncomputable instance instCommRing : CommRing SZStuffleAlgebra where
  add_assoc x y z := by ext1; exact add_assoc x.toRaw y.toRaw z.toRaw
  zero_add x := by ext1; exact zero_add x.toRaw
  add_zero x := by ext1; exact add_zero x.toRaw
  nsmul n x := n • x
  nsmul_zero x := by ext1; exact zero_smul ℕ x.toRaw
  nsmul_succ n x := by ext1; exact succ_nsmul x.toRaw n
  zsmul z x := z • x
  zsmul_zero' x := by ext1; exact zero_smul ℤ x.toRaw
  zsmul_succ' n x := by ext1; exact SubNegMonoid.zsmul_succ' n x.toRaw
  zsmul_neg' n x := by ext1; exact SubNegMonoid.zsmul_neg' n x.toRaw
  neg_add_cancel x := by ext1; exact neg_add_cancel x.toRaw
  add_comm x y := by ext1; exact add_comm x.toRaw y.toRaw
  sub_eq_add_neg x y := by ext1; exact sub_eq_add_neg x.toRaw y.toRaw
  left_distrib x y z := by ext1; exact map_add (szStuffle x.toRaw) y.toRaw z.toRaw
  right_distrib x y z := by ext1; exact LinearMap.map_add₂ szStuffle x.toRaw y.toRaw z.toRaw
  zero_mul x := by ext1; simp
  mul_zero x := by ext1; simp
  mul_assoc x y z := by ext1; exact szStuffle_assoc x.toRaw y.toRaw z.toRaw
  one_mul x := by ext1; exact szStuffle_one_left x.toRaw
  mul_one x := by ext1; exact szStuffle_one_right x.toRaw
  mul_comm x y := by ext1; exact szStuffle_comm x.toRaw y.toRaw
  natCast n := n
  natCast_zero := by ext1; exact Nat.cast_zero
  natCast_succ n := by ext1; exact Nat.cast_succ n
  intCast z := z
  intCast_ofNat n := by ext1; exact Int.cast_natCast n
  intCast_negSucc n := by ext1; exact Int.cast_negSucc n

/-- Commutative $\mathbb{Q}$-algebra structure on `SZStuffleAlgebra`. -/
noncomputable instance instAlgebra : Algebra ℚ SZStuffleAlgebra where
  smul q x := q • x
  algebraMap :=
    { toFun q := ofRaw (algebraMap ℚ SZWordAlgebra q)
      map_one' := by ext1; exact map_one (algebraMap ℚ SZWordAlgebra)
      map_mul' q₁ q₂ := by
        ext1; change algebraMap ℚ SZWordAlgebra (q₁ * q₂) =
          szStuffle (algebraMap ℚ SZWordAlgebra q₁) (algebraMap ℚ SZWordAlgebra q₂)
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one q₁,
          Algebra.algebraMap_eq_smul_one q₂, LinearMap.map_smul₂, map_smul, szStuffle_one_left,
          smul_smul]
      map_zero' := by ext1; exact map_zero (algebraMap ℚ SZWordAlgebra)
      map_add' q₁ q₂ := by ext1; exact map_add (algebraMap ℚ SZWordAlgebra) q₁ q₂ }
  commutes' q x := by apply mul_comm
  smul_def' q x := by
    ext1; change q • x.toRaw = szStuffle (algebraMap ℚ SZWordAlgebra q) x.toRaw
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.map_smul₂, szStuffle_one_left]

/-- Canonical $\mathbb{Q}$-linear equivalence between `SZStuffleAlgebra` and `SZWordAlgebra`. -/
noncomputable def toLinearEquiv : SZStuffleAlgebra ≃ₗ[ℚ] SZWordAlgebra where
  toFun := toRaw
  invFun := ofRaw
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp]
lemma toLinearEquiv_apply (x : SZStuffleAlgebra) : toLinearEquiv x = x.toRaw := rfl

@[simp]
lemma toLinearEquiv_symm_apply (f : SZWordAlgebra) : toLinearEquiv.symm f = ofRaw f := rfl

end SZStuffleAlgebra

end StuffleProduct

/-! ### Section 3: Admissible Words, Block Bijection, Right Peeling, and Subalgebra -/

section AdmissibleWords

/-- A Schlesinger–Zudilin word $w \in \mathcal{U}^*$ is admissible ($w \in \mathcal{U}^{*,\circ}$)
if it does not begin with $u_0$. -/
def IsAdmissibleSZWord (w : SZWord) : Prop := w.toList.head? ≠ some 0

@[simp, grind =]
lemma isAdmissibleSZWord_iff (w : SZWord) :
    IsAdmissibleSZWord w ↔ w.toList.head? ≠ some 0 := Iff.rfl

/-- Decidability of `IsAdmissibleSZWord`. -/
instance instDecidablePredIsAdmissibleSZWord : DecidablePred IsAdmissibleSZWord := fun w ↦ by
  rw [isAdmissibleSZWord_iff]; infer_instance

lemma isAdmissibleSZWord_iff_not_exists_zero_mul (w : SZWord) :
    IsAdmissibleSZWord w ↔ ¬ ∃ u, w = szLetter 0 * u := by
  rw [isAdmissibleSZWord_iff]
  constructor
  · rintro hw ⟨u, rfl⟩
    exact hw (by simp)
  · intro h h0
    cases hl : w.toList with
    | nil => simp [hl] at h0
    | cons a rest =>
      simp only [hl, List.head?_cons, Option.some.injEq] at h0
      subst h0
      refine h ⟨FreeMonoid.ofList rest, FreeMonoid.toListEquiv.injective ?_⟩
      change w.toList = (szLetter 0 * FreeMonoid.ofList rest).toList
      simp [hl]

lemma isAdmissibleSZWord_one : IsAdmissibleSZWord 1 := by
  simp [isAdmissibleSZWord_iff]

lemma not_isAdmissibleSZWord_szLetter_zero : ¬ IsAdmissibleSZWord (szLetter 0) := by
  simp [isAdmissibleSZWord_iff]

lemma not_isAdmissibleSZWord_szLetter_zero_mul (u : SZWord) :
    ¬ IsAdmissibleSZWord (szLetter 0 * u) := by
  simp [isAdmissibleSZWord_iff]

lemma isAdmissibleSZWord_szLetter_mul_of_pos {j : ℕ} (hj : 0 < j) (u : SZWord) :
    IsAdmissibleSZWord (szLetter j * u) := by
  simp [isAdmissibleSZWord_iff, hj.ne']

lemma isAdmissibleSZWord_szLetter_of_pos {j : ℕ} (hj : 0 < j) :
    IsAdmissibleSZWord (szLetter j) := by
  simpa using isAdmissibleSZWord_szLetter_mul_of_pos hj 1

lemma isAdmissibleSZWord_mul {u v : SZWord} (hu : IsAdmissibleSZWord u)
    (hv : IsAdmissibleSZWord v) : IsAdmissibleSZWord (u * v) := by
  cases hl : u.toList with
  | nil =>
    have hu1 : u = 1 := FreeMonoid.toListEquiv.injective hl
    simpa [hu1] using hv
  | cons a rest =>
    rw [isAdmissibleSZWord_iff] at hu ⊢
    simp only [hl, List.head?_cons, ne_eq, Option.some.injEq] at hu
    simp [FreeMonoid.toList_mul, hl, hu]

lemma isAdmissibleSZWord_of_mem_wordStuffle {u v w : SZWord}
    (hu : IsAdmissibleSZWord u) (hv : IsAdmissibleSZWord v) (hw : w ∈ wordStuffle u v) :
    IsAdmissibleSZWord w := by
  rcases List.mem_map.mp hw with ⟨l, hl, rfl⟩
  rw [isAdmissibleSZWord_iff, FreeMonoid.toList_ofList]
  cases hu_l : u.toList with
  | nil =>
    rw [hu_l, listStuffle_nil_left, List.mem_singleton] at hl
    exact hl ▸ hv
  | cons a us =>
    have ha : a ≠ 0 := by simpa [isAdmissibleSZWord_iff, hu_l] using hu
    cases hv_l : v.toList with
    | nil =>
      rw [hv_l, listStuffle_nil_right, List.mem_singleton] at hl
      exact hl ▸ hu
    | cons b vs =>
      have hb : b ≠ 0 := by simpa [isAdmissibleSZWord_iff, hv_l] using hv
      rw [hu_l, hv_l, listStuffle_cons_cons] at hl
      simp only [List.mem_append, List.mem_map] at hl
      rcases hl with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
      · simp [ha]
      · simp [hb]
      · simp [Nat.add_eq_zero_iff, ha]

lemma wordDepth_eq_zero_iff_eq_one {w : SZWord} (hw : IsAdmissibleSZWord w) :
    wordDepth w = 0 ↔ w = 1 := by
  constructor
  · intro hd
    cases hl : w.toList with
    | nil => exact FreeMonoid.toListEquiv.injective hl
    | cons a rest =>
      have ha : a ≠ 0 := by simpa [isAdmissibleSZWord_iff, hl] using hw
      rw [wordDepth_def, hl, List.filter_cons_of_pos (by simpa using ha), List.length_cons] at hd
      exact absurd hd (Nat.succ_ne_zero _)
  · rintro rfl; exact wordDepth_one

/-- Convert a list of blocks `[(k₁, z₁), ..., (kᵣ, zᵣ)]` in `ℕ+ × ℕ` into the admissible word
$u_{k_1} u_0^{z_1} \cdots u_{k_r} u_0^{z_r}$. -/
def szWordOfBlocks : List (ℕ+ × ℕ) → SZWord
  | [] => 1
  | (k, z) :: bs => szLetter k.val * szLetter 0 ^ z * szWordOfBlocks bs

@[simp] lemma szWordOfBlocks_nil : szWordOfBlocks [] = 1 := rfl

@[simp]
lemma szWordOfBlocks_cons (k : ℕ+) (z : ℕ) (bs : List (ℕ+ × ℕ)) :
    szWordOfBlocks ((k, z) :: bs) = szLetter k.val * szLetter 0 ^ z * szWordOfBlocks bs := rfl

lemma szWordOfBlocks_append (bs₁ bs₂ : List (ℕ+ × ℕ)) :
    szWordOfBlocks (bs₁ ++ bs₂) = szWordOfBlocks bs₁ * szWordOfBlocks bs₂ := by
  induction bs₁ with
  | nil => simp
  | cons kz bs₁ ih =>
    rcases kz with ⟨k, z⟩
    simp [ih, mul_assoc]

@[simp]
lemma wordDepth_szWordOfBlocks (bs : List (ℕ+ × ℕ)) :
    wordDepth (szWordOfBlocks bs) = bs.length := by
  induction bs with
  | nil => rfl
  | cons kz bs ih =>
    rcases kz with ⟨k, z⟩
    rw [szWordOfBlocks_cons, wordDepth_mul, wordDepth_mul, wordDepth_szLetter_of_pos k.pos,
      wordDepth_szLetter_zero_pow, ih, add_zero, List.length_cons, add_comm]

lemma isAdmissibleSZWord_szWordOfBlocks (bs : List (ℕ+ × ℕ)) :
    IsAdmissibleSZWord (szWordOfBlocks bs) := by
  cases bs with
  | nil => exact isAdmissibleSZWord_one
  | cons kz bs =>
    rcases kz with ⟨k, z⟩
    rw [szWordOfBlocks_cons, mul_assoc]
    exact isAdmissibleSZWord_szLetter_mul_of_pos k.pos _

/-- Auxiliary decoder accumulating trailing zeros after a positive letter `k : ℕ+`. -/
def szBlocksAfterPos (k : ℕ+) (acc : ℕ) : List ℕ → List (ℕ+ × ℕ)
  | [] => [(k, acc)]
  | a :: rest =>
      if ha : a = 0 then
        szBlocksAfterPos k (acc + 1) rest
      else
        (k, acc) :: szBlocksAfterPos ⟨a, Nat.pos_of_ne_zero ha⟩ 0 rest

/-- Decode a letter list in `List ℕ` into its `ℕ+ × ℕ` block decomposition (returning `[]` on `[]`
or lists starting with `0`). -/
def szListToBlocks : List ℕ → List (ℕ+ × ℕ)
  | [] => []
  | a :: rest =>
      if ha : a = 0 then []
      else szBlocksAfterPos ⟨a, Nat.pos_of_ne_zero ha⟩ 0 rest

@[simp] lemma szListToBlocks_nil : szListToBlocks [] = [] := rfl

private lemma szBlocksAfterPos_replicate_zero (k : ℕ+) (acc z : ℕ) (rest : List ℕ) :
    szBlocksAfterPos k acc (List.replicate z 0 ++ rest) =
      szBlocksAfterPos k (acc + z) rest := by
  induction z generalizing acc with
  | zero => simp
  | succ z ih =>
    simp only [List.replicate_succ, List.cons_append, szBlocksAfterPos, dite_true]
    rw [ih (acc + 1), Nat.add_right_comm, Nat.add_assoc]

private lemma szBlocksAfterPos_cons_pos (k : ℕ+) (acc : ℕ) (b : ℕ+) (rest : List ℕ) :
    szBlocksAfterPos k acc (b.val :: rest) = (k, acc) :: szBlocksAfterPos b 0 rest := by
  rw [szBlocksAfterPos, dite_eq_right b.ne_zero]; rfl

private lemma szListToBlocks_cons_pos (b : ℕ+) (rest : List ℕ) :
    szListToBlocks (b.val :: rest) = szBlocksAfterPos b 0 rest := by
  rw [szListToBlocks, dite_eq_right b.ne_zero]; rfl

private lemma szBlocksAfterPos_szWordOfBlocks (k : ℕ+) (acc : ℕ) (bs : List (ℕ+ × ℕ)) :
    szBlocksAfterPos k acc (szWordOfBlocks bs).toList = (k, acc) :: bs := by
  induction bs generalizing k acc with
  | nil => rfl
  | cons b bs ih =>
    rcases b with ⟨k', z'⟩
    rw [szWordOfBlocks_cons, FreeMonoid.toList_mul, FreeMonoid.toList_mul, toList_szLetter,
      toList_szLetter_pow, List.append_assoc, List.singleton_append, szBlocksAfterPos_cons_pos,
      szBlocksAfterPos_replicate_zero, zero_add, ih k' z']

private lemma szWordOfBlocks_szBlocksAfterPos (k : ℕ+) (acc : ℕ) (rest : List ℕ) :
    (szWordOfBlocks (szBlocksAfterPos k acc rest)).toList =
      k.val :: (List.replicate acc 0 ++ rest) := by
  induction rest generalizing k acc with
  | nil =>
    change (szWordOfBlocks [(k, acc)]).toList = k.val :: (List.replicate acc 0 ++ [])
    simp [FreeMonoid.toList_mul, toList_szLetter_pow]
  | cons a rest ih =>
    simp only [szBlocksAfterPos]
    split_ifs with ha
    · subst ha
      rw [ih k (acc + 1), List.replicate_succ', List.append_assoc, List.singleton_append]
    · rw [szWordOfBlocks_cons, FreeMonoid.toList_mul, FreeMonoid.toList_mul, toList_szLetter,
        toList_szLetter_pow, ih ⟨a, Nat.pos_of_ne_zero ha⟩ 0]
      simp

/-- Exact bijection between block lists `List (ℕ+ × ℕ)` and admissible Schlesinger–Zudilin words
$\mathcal{U}^{*,\circ}$, sending $[(k_1, z_1), \dots, (k_r, z_r)] \mapsto
u_{k_1} u_0^{z_1} \cdots u_{k_r} u_0^{z_r}$. -/
def szBlockEquiv : List (ℕ+ × ℕ) ≃ {w : SZWord // IsAdmissibleSZWord w} where
  toFun bs := ⟨szWordOfBlocks bs, isAdmissibleSZWord_szWordOfBlocks bs⟩
  invFun w := szListToBlocks w.val.toList
  left_inv bs := by
    cases bs with
    | nil => rfl
    | cons kz bs =>
      rcases kz with ⟨k, z⟩
      change szListToBlocks (szWordOfBlocks ((k, z) :: bs)).toList = (k, z) :: bs
      rw [szWordOfBlocks_cons, FreeMonoid.toList_mul, FreeMonoid.toList_mul, toList_szLetter,
        toList_szLetter_pow, List.append_assoc, List.singleton_append, szListToBlocks_cons_pos,
        szBlocksAfterPos_replicate_zero, zero_add, szBlocksAfterPos_szWordOfBlocks]
  right_inv w := by
    ext1; rcases w with ⟨w, hw⟩
    apply FreeMonoid.toListEquiv.injective
    change (szWordOfBlocks (szListToBlocks w.toList)).toList = w.toList
    cases hl : w.toList with
    | nil => rfl
    | cons a rest =>
      have ha : a ≠ 0 := by simpa [isAdmissibleSZWord_iff, hl] using hw
      let b : ℕ+ := ⟨a, Nat.pos_of_ne_zero ha⟩
      change (szWordOfBlocks (szListToBlocks (b.val :: rest))).toList = b.val :: rest
      rw [szListToBlocks_cons_pos]
      simpa using szWordOfBlocks_szBlocksAfterPos b 0 rest

@[simp, grind =]
lemma szBlockEquiv_apply (bs : List (ℕ+ × ℕ)) :
    (szBlockEquiv bs).val = szWordOfBlocks bs := rfl

@[simp, grind =]
lemma szBlockEquiv_symm_apply (w : {w : SZWord // IsAdmissibleSZWord w}) :
    szBlockEquiv.symm w = szListToBlocks w.val.toList := rfl

/-- Append a right block $u_j u_0^n$ to a word $w' \in \mathcal{U}^*$. -/
def szSnoc (w' : SZWord) (j n : ℕ) : SZWord :=
  w' * szLetter j * szLetter 0 ^ n

lemma szSnoc_def (w' : SZWord) (j n : ℕ) :
    szSnoc w' j n = w' * szLetter j * szLetter 0 ^ n := rfl

lemma single_szSnoc (w' : SZWord) (j n : ℕ) :
    MonoidAlgebra.single (szSnoc w' j n) (1 : ℚ) =
      MonoidAlgebra.single w' 1 * szLetterAlg j * szLetterAlg 0 ^ n := by
  rw [szSnoc_def, szLetterAlg_def, szLetterAlg_pow_zero_eq_single,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, one_mul]

/-- Auxiliary scanner on a reversed letter list peeling leading zeros and the first positive
letter. -/
def szPeelRev : List ℕ → ℕ → SZWord × ℕ × ℕ
  | [], n => (1, 0, n)
  | 0 :: rest, n => szPeelRev rest (n + 1)
  | (k + 1) :: rest, n => (FreeMonoid.ofList rest.reverse, k + 1, n)

private lemma szPeelRev_replicate_zero (m : ℕ) (rest : List ℕ) (acc : ℕ) :
    szPeelRev (List.replicate m 0 ++ rest) acc = szPeelRev rest (acc + m) := by
  induction m generalizing acc with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, szPeelRev]
    rw [ih (acc + 1), Nat.add_right_comm, Nat.add_assoc]

private lemma szPeelRev_szSnoc (w' : SZWord) {j : ℕ} (hj : 0 < j) (n : ℕ) :
    szPeelRev (szSnoc w' j n).toList.reverse 0 = (w', j, n) := by
  have hrev : (szSnoc w' j n).toList.reverse =
      List.replicate n 0 ++ (j :: w'.toList.reverse) := by
    rw [szSnoc_def, FreeMonoid.toList_mul, FreeMonoid.toList_mul, toList_szLetter,
      toList_szLetter_pow, List.reverse_append, List.reverse_append, List.reverse_replicate,
      List.reverse_singleton, List.singleton_append]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [hrev, szPeelRev_replicate_zero, zero_add, szPeelRev, List.reverse_reverse,
    FreeMonoid.ofList_toList]

/-- Canonical prefix obtained by peeling the final block $u_j u_0^n$ ($j > 0$) off a word. -/
def admissibleInit (w : SZWord) : SZWord := (szPeelRev w.toList.reverse 0).1

/-- Final positive letter index $j > 0$ peeled from the right of a word (`0` if none exists). -/
def admissibleLastPos (w : SZWord) : ℕ := (szPeelRev w.toList.reverse 0).2.1

/-- Number $n \ge 0$ of trailing $u_0$ letters at the right end of a word. -/
def admissibleTrailingZeros (w : SZWord) : ℕ := (szPeelRev w.toList.reverse 0).2.2

@[simp]
lemma admissibleInit_szSnoc {w' : SZWord} {j n : ℕ} (hj : 0 < j) :
    admissibleInit (szSnoc w' j n) = w' := by
  rw [admissibleInit, szPeelRev_szSnoc w' hj n]

@[simp]
lemma admissibleLastPos_szSnoc {w' : SZWord} {j n : ℕ} (hj : 0 < j) :
    admissibleLastPos (szSnoc w' j n) = j := by
  rw [admissibleLastPos, szPeelRev_szSnoc w' hj n]

@[simp]
lemma admissibleTrailingZeros_szSnoc {w' : SZWord} {j n : ℕ} (hj : 0 < j) :
    admissibleTrailingZeros (szSnoc w' j n) = n := by
  rw [admissibleTrailingZeros, szPeelRev_szSnoc w' hj n]

/-- Right-block concatenation `szSnoc` is injective on all triples `(u, j, n)` with `0 < j`. -/
theorem szSnoc_inj {u₁ u₂ : SZWord} {j₁ j₂ n₁ n₂ : ℕ} (hj₁ : 0 < j₁) (hj₂ : 0 < j₂)
    (h : szSnoc u₁ j₁ n₁ = szSnoc u₂ j₂ n₂) : u₁ = u₂ ∧ j₁ = j₂ ∧ n₁ = n₂ := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg admissibleInit h
    rwa [admissibleInit_szSnoc hj₁, admissibleInit_szSnoc hj₂] at this
  · have := congrArg admissibleLastPos h
    rwa [admissibleLastPos_szSnoc hj₁, admissibleLastPos_szSnoc hj₂] at this
  · have := congrArg admissibleTrailingZeros h
    rwa [admissibleTrailingZeros_szSnoc hj₁, admissibleTrailingZeros_szSnoc hj₂] at this

private lemma exists_eq_szSnoc_of_isAdmissible {w : SZWord} (hw : IsAdmissibleSZWord w)
    (hne : w ≠ 1) :
    ∃ bs' : List (ℕ+ × ℕ), ∃ k : ℕ+, ∃ z : ℕ,
      w = szSnoc (szWordOfBlocks bs') k.val z := by
  let bs := szBlockEquiv.symm ⟨w, hw⟩
  have hw_eq : szWordOfBlocks bs = w :=
    congrArg Subtype.val (szBlockEquiv.apply_symm_apply ⟨w, hw⟩)
  have hbs : bs ≠ [] := fun h0 ↦ hne (by rw [← hw_eq, h0, szWordOfBlocks_nil])
  refine ⟨bs.dropLast, (bs.getLast hbs).1, (bs.getLast hbs).2, ?_⟩
  conv_lhs => rw [← hw_eq, ← List.dropLast_concat_getLast hbs]
  rw [szWordOfBlocks_append, szWordOfBlocks_cons, szWordOfBlocks_nil, mul_one, ← mul_assoc,
    szSnoc_def]

lemma isAdmissibleSZWord_admissibleInit {w : SZWord} (hw : IsAdmissibleSZWord w) (hne : w ≠ 1) :
    IsAdmissibleSZWord (admissibleInit w) := by
  obtain ⟨bs', k, z, rfl⟩ := exists_eq_szSnoc_of_isAdmissible hw hne
  rw [admissibleInit_szSnoc k.pos]
  exact isAdmissibleSZWord_szWordOfBlocks bs'

lemma admissibleLastPos_pos {w : SZWord} (hw : IsAdmissibleSZWord w) (hne : w ≠ 1) :
    0 < admissibleLastPos w := by
  obtain ⟨bs', k, z, rfl⟩ := exists_eq_szSnoc_of_isAdmissible hw hne
  rw [admissibleLastPos_szSnoc k.pos]
  exact k.pos

lemma eq_szSnoc_admissibleInit {w : SZWord} (hw : IsAdmissibleSZWord w) (hne : w ≠ 1) :
    w = szSnoc (admissibleInit w) (admissibleLastPos w) (admissibleTrailingZeros w) := by
  obtain ⟨bs', k, z, hw_eq⟩ := exists_eq_szSnoc_of_isAdmissible hw hne
  conv_rhs =>
    rw [hw_eq, admissibleInit_szSnoc k.pos, admissibleLastPos_szSnoc k.pos,
      admissibleTrailingZeros_szSnoc k.pos]
  exact hw_eq

lemma wordDepth_admissibleInit {w : SZWord} (hw : IsAdmissibleSZWord w) (hne : w ≠ 1) :
    wordDepth (admissibleInit w) + 1 = wordDepth w := by
  obtain ⟨bs', k, z, rfl⟩ := exists_eq_szSnoc_of_isAdmissible hw hne
  rw [admissibleInit_szSnoc k.pos, szSnoc_def, wordDepth_mul, wordDepth_mul,
    wordDepth_szLetter_of_pos k.pos, wordDepth_szLetter_zero_pow, add_zero]

/-- The $\mathbb{Q}$-submodule $\mathbb{Q}\langle \mathcal{U} \rangle^\circ \subseteq
\mathbb{Q}\langle \mathcal{U} \rangle$ spanned by admissible words $\mathcal{U}^{*,\circ}$. -/
noncomputable def AdmissibleSZSubmodule : Submodule ℚ SZWordAlgebra :=
  MonoidAlgebra.supported ℚ ℚ {w : SZWord | IsAdmissibleSZWord w}

lemma admissibleSZSubmodule_def :
    AdmissibleSZSubmodule = MonoidAlgebra.supported ℚ ℚ {w : SZWord | IsAdmissibleSZWord w} := rfl

@[simp, grind =]
lemma mem_admissibleSZSubmodule_iff {f : SZWordAlgebra} :
    f ∈ AdmissibleSZSubmodule ↔ ∀ w : SZWord, f.coeff w ≠ 0 → IsAdmissibleSZWord w := by
  rw [admissibleSZSubmodule_def, MonoidAlgebra.mem_supported']
  exact ⟨fun h w hw ↦ Classical.byContradiction fun hn ↦ hw (h w hn),
    fun h w hn ↦ Classical.byContradiction fun hw ↦ hn (h w hw)⟩

lemma single_mem_admissibleSZSubmodule {w : SZWord} (hw : IsAdmissibleSZWord w) (c : ℚ) :
    MonoidAlgebra.single w c ∈ AdmissibleSZSubmodule := by
  rw [mem_admissibleSZSubmodule_iff]; intro w' hw'
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hw'
  split_ifs at hw' with h
  · exact h ▸ hw
  · exact absurd rfl hw'

lemma one_mem_admissibleSZSubmodule : (1 : SZWordAlgebra) ∈ AdmissibleSZSubmodule :=
  single_mem_admissibleSZSubmodule isAdmissibleSZWord_one 1

lemma mul_mem_admissibleSZSubmodule {f g : SZWordAlgebra}
    (hf : f ∈ AdmissibleSZSubmodule) (hg : g ∈ AdmissibleSZSubmodule) :
    f * g ∈ AdmissibleSZSubmodule := by
  rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g, Finsupp.sum_mul]
  refine Submodule.sum_mem _ fun u hu ↦ ?_
  dsimp only; rw [Finsupp.mul_sum]
  refine Submodule.sum_mem _ fun v hv ↦ ?_
  dsimp only; rw [MonoidAlgebra.single_mul_single]
  exact single_mem_admissibleSZSubmodule
    (isAdmissibleSZWord_mul (mem_admissibleSZSubmodule_iff.mp hf u (Finsupp.mem_support_iff.mp hu))
      (mem_admissibleSZSubmodule_iff.mp hg v (Finsupp.mem_support_iff.mp hv))) _

private lemma submodule_list_sum_mem {M : Type*} [AddCommGroup M] [Module ℚ M]
    (S : Submodule ℚ M) {l : List M} (hl : ∀ z ∈ l, z ∈ S) : l.sum ∈ S := by
  induction l with
  | nil => exact S.zero_mem
  | cons z zs ih =>
    exact S.add_mem (hl z List.mem_cons_self) (ih fun w hw ↦ hl w (List.mem_cons_of_mem z hw))

/-- Closure of `AdmissibleSZSubmodule` under the Schlesinger–Zudilin stuffle product `szStuffle`. -/
theorem szStuffle_mem_admissibleSZSubmodule {f g : SZWordAlgebra}
    (hf : f ∈ AdmissibleSZSubmodule) (hg : g ∈ AdmissibleSZSubmodule) :
    szStuffle f g ∈ AdmissibleSZSubmodule := by
  rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun v hv ↦ Submodule.sum_mem _ fun u hu ↦ ?_
  rw [szStuffle_single]
  refine Submodule.smul_mem _ _ (submodule_list_sum_mem _ fun z hz ↦ ?_)
  rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
  exact single_mem_admissibleSZSubmodule
    (isAdmissibleSZWord_of_mem_wordStuffle
      (mem_admissibleSZSubmodule_iff.mp hf u (Finsupp.mem_support_iff.mp hu))
      (mem_admissibleSZSubmodule_iff.mp hg v (Finsupp.mem_support_iff.mp hv)) hw) 1

/-- The admissible $\mathbb{Q}$-subalgebra $\mathbb{Q}\langle \mathcal{U} \rangle^\circ \subseteq
\mathrm{SZStuffleAlgebra}$ under the Schlesinger–Zudilin stuffle product. -/
noncomputable def admissibleSZSubalgebra : Subalgebra ℚ SZStuffleAlgebra where
  carrier := {x : SZStuffleAlgebra | x.toRaw ∈ AdmissibleSZSubmodule}
  mul_mem' hx hy := by exact szStuffle_mem_admissibleSZSubmodule hx hy
  one_mem' := by exact one_mem_admissibleSZSubmodule
  add_mem' hx hy := by exact AdmissibleSZSubmodule.add_mem hx hy
  zero_mem' := by exact AdmissibleSZSubmodule.zero_mem
  algebraMap_mem' q := by
    change algebraMap ℚ SZWordAlgebra q ∈ AdmissibleSZSubmodule
    rw [Algebra.algebraMap_eq_smul_one]
    exact AdmissibleSZSubmodule.smul_mem q one_mem_admissibleSZSubmodule

@[simp, grind =]
lemma mem_admissibleSZSubalgebra_iff {x : SZStuffleAlgebra} :
    x ∈ admissibleSZSubalgebra ↔ x.toRaw ∈ AdmissibleSZSubmodule := Iff.rfl

/-- Type alias for the commutative admissible stuffle $\mathbb{Q}$-algebra
$\mathbb{Q}\langle \mathcal{U} \rangle^\circ$. -/
abbrev AdmissibleSZAlgebra : Type := admissibleSZSubalgebra

end AdmissibleWords

/-! ### Section 4: Schlesinger–Zudilin Duality Involution $\tau$ -/

section Duality

/-- Block-level Schlesinger–Zudilin duality $\tau$, reversing the list of blocks and sending each
block $(k, z) \in \mathbb{N}_+ \times \mathbb{N}$ to $(z + 1, k - 1)$. -/
def szDualBlocks (bs : List (ℕ+ × ℕ)) : List (ℕ+ × ℕ) :=
  bs.reverse.map fun kz ↦ (⟨kz.2 + 1, Nat.succ_pos kz.2⟩, kz.1.val - 1)

lemma szDualBlocks_def (bs : List (ℕ+ × ℕ)) :
    szDualBlocks bs = bs.reverse.map fun kz ↦ (⟨kz.2 + 1, Nat.succ_pos kz.2⟩, kz.1.val - 1) := rfl

@[simp] lemma szDualBlocks_nil : szDualBlocks [] = [] := rfl

lemma szDualBlocks_involutive : Function.Involutive szDualBlocks := fun bs ↦ by
  rw [szDualBlocks_def, szDualBlocks_def, ← List.map_reverse, List.reverse_reverse, List.map_map]
  conv_rhs => rw [← List.map_id bs]
  refine List.map_congr_left fun kz _ ↦ ?_
  rcases kz with ⟨k, z⟩
  simp only [Function.comp_apply, id_eq]
  exact Prod.ext (PNat.eq (Nat.sub_add_cancel k.pos)) rfl

/-- The Schlesinger–Zudilin duality equivalence $\tau : \mathcal{U}^{*,\circ} \simeq
\mathcal{U}^{*,\circ}$ on admissible words. -/
def szDualWord : {w : SZWord // IsAdmissibleSZWord w} ≃ {w : SZWord // IsAdmissibleSZWord w} where
  toFun w := szBlockEquiv (szDualBlocks (szBlockEquiv.symm w))
  invFun w := szBlockEquiv (szDualBlocks (szBlockEquiv.symm w))
  left_inv w := by
    dsimp only
    rw [Equiv.symm_apply_apply, szDualBlocks_involutive, Equiv.apply_symm_apply]
  right_inv w := by
    dsimp only
    rw [Equiv.symm_apply_apply, szDualBlocks_involutive, Equiv.apply_symm_apply]

lemma szDualWord_involutive : Function.Involutive szDualWord := fun w ↦
  szDualWord.left_inv w

@[simp]
lemma szDualWord_symm : szDualWord.symm = szDualWord := rfl

@[simp]
lemma szDualWord_szBlockEquiv (bs : List (ℕ+ × ℕ)) :
    szDualWord (szBlockEquiv bs) = szBlockEquiv (szDualBlocks bs) := by
  change szBlockEquiv (szDualBlocks (szBlockEquiv.symm (szBlockEquiv bs))) = _
  rw [Equiv.symm_apply_apply]

@[simp]
lemma szDualWord_one :
    szDualWord ⟨1, isAdmissibleSZWord_one⟩ = ⟨1, isAdmissibleSZWord_one⟩ := by
  exact szDualWord_szBlockEquiv []

/-- Raw $\mathbb{Q}$-linear lift of `szDualWord` to `SZWordAlgebra` (vanishing on words starting
with $u_0$). -/
noncomputable def szDualRaw : SZWordAlgebra →ₗ[ℚ] SZWordAlgebra :=
  szLinearLift fun w ↦
    if hw : IsAdmissibleSZWord w then
      MonoidAlgebra.single (szDualWord ⟨w, hw⟩).val 1
    else 0

@[simp, grind =]
lemma szDualRaw_single (w : SZWord) (c : ℚ) :
    szDualRaw (MonoidAlgebra.single w c) =
      if hw : IsAdmissibleSZWord w then
        MonoidAlgebra.single (szDualWord ⟨w, hw⟩).val c
      else 0 := by
  rw [szDualRaw, szLinearLift_single]
  split_ifs with hw
  · simp [MonoidAlgebra.smul_single]
  · simp

@[simp]
lemma szDualRaw_one : szDualRaw 1 = 1 := by
  change szDualRaw (MonoidAlgebra.single 1 1) = MonoidAlgebra.single 1 1
  rw [szDualRaw_single, dite_eq_left isAdmissibleSZWord_one, szDualWord_one]

lemma szDualRaw_mem_admissibleSZSubmodule (f : SZWordAlgebra) :
    szDualRaw f ∈ AdmissibleSZSubmodule := by
  rw [← MonoidAlgebra.sum_coeff_single f, map_finsuppSum]
  refine Submodule.sum_mem _ fun w _ ↦ ?_
  dsimp only; rw [szDualRaw_single]
  split_ifs with hw
  · exact single_mem_admissibleSZSubmodule (szDualWord ⟨w, hw⟩).property _
  · exact Submodule.zero_mem _

lemma szDualRaw_involutive {f : SZWordAlgebra} (hf : f ∈ AdmissibleSZSubmodule) :
    szDualRaw (szDualRaw f) = f := by
  rw [← MonoidAlgebra.sum_coeff_single f, map_finsuppSum, map_finsuppSum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  dsimp only
  have hadm : IsAdmissibleSZWord w :=
    mem_admissibleSZSubmodule_iff.mp hf w (Finsupp.mem_support_iff.mp hw)
  rw [szDualRaw_single, dite_eq_left hadm, szDualRaw_single,
    dite_eq_left (szDualWord ⟨w, hadm⟩).property]
  simp [szDualWord_involutive ⟨w, hadm⟩]

/-- The Schlesinger–Zudilin duality involution $\tau$ as a $\mathbb{Q}$-linear equivalence on
`AdmissibleSZSubmodule`. -/
noncomputable def szDualSubmodule : AdmissibleSZSubmodule ≃ₗ[ℚ] AdmissibleSZSubmodule where
  toFun x := ⟨szDualRaw x.val, szDualRaw_mem_admissibleSZSubmodule x.val⟩
  invFun x := ⟨szDualRaw x.val, szDualRaw_mem_admissibleSZSubmodule x.val⟩
  left_inv x := by ext1; exact szDualRaw_involutive x.property
  right_inv x := by ext1; exact szDualRaw_involutive x.property
  map_add' x y := by ext1; exact map_add szDualRaw x.val y.val
  map_smul' q x := by ext1; exact map_smul szDualRaw q x.val

lemma szDualSubmodule_involutive : Function.Involutive szDualSubmodule := fun x ↦
  szDualSubmodule.left_inv x

/-- The Schlesinger–Zudilin duality involution $\tau$ as a $\mathbb{Q}$-linear equivalence on the
admissible stuffle algebra `AdmissibleSZAlgebra`. -/
noncomputable def szDualAlg : AdmissibleSZAlgebra ≃ₗ[ℚ] AdmissibleSZAlgebra where
  toFun x := ⟨SZStuffleAlgebra.ofRaw (szDualRaw x.val.toRaw),
    szDualRaw_mem_admissibleSZSubmodule x.val.toRaw⟩
  invFun x := ⟨SZStuffleAlgebra.ofRaw (szDualRaw x.val.toRaw),
    szDualRaw_mem_admissibleSZSubmodule x.val.toRaw⟩
  left_inv x := by
    ext1; apply SZStuffleAlgebra.ext
    exact szDualRaw_involutive x.property
  right_inv x := by
    ext1; apply SZStuffleAlgebra.ext
    exact szDualRaw_involutive x.property
  map_add' x y := by
    ext1; apply SZStuffleAlgebra.ext
    exact map_add szDualRaw x.val.toRaw y.val.toRaw
  map_smul' q x := by
    ext1; apply SZStuffleAlgebra.ext
    exact map_smul szDualRaw q x.val.toRaw

lemma szDualAlg_involutive : Function.Involutive szDualAlg := fun x ↦
  szDualAlg.left_inv x

@[simp]
lemma szDualAlg_symm : szDualAlg.symm = szDualAlg := rfl

@[simp]
lemma szDualAlg_one : szDualAlg 1 = 1 := by
  ext1; apply SZStuffleAlgebra.ext
  exact szDualRaw_one

/-- Basis element in `AdmissibleSZAlgebra` corresponding to an admissible word. -/
noncomputable def admissibleWordAlg (w : {w : SZWord // IsAdmissibleSZWord w}) :
    AdmissibleSZAlgebra :=
  ⟨SZStuffleAlgebra.ofRaw (MonoidAlgebra.single w.val 1),
    single_mem_admissibleSZSubmodule w.property 1⟩

@[simp]
lemma szDualAlg_admissibleWordAlg (w : {w : SZWord // IsAdmissibleSZWord w}) :
    szDualAlg (admissibleWordAlg w) = admissibleWordAlg (szDualWord w) := by
  ext1; apply SZStuffleAlgebra.ext
  change szDualRaw (MonoidAlgebra.single w.val 1) = MonoidAlgebra.single (szDualWord w).val 1
  rw [szDualRaw_single, dite_eq_left w.property]

/-- Duality $\tau$ fixes the weight-$1$ generator $u_1$. -/
theorem szDualWord_szLetter_one :
    szDualWord ⟨szLetter 1, isAdmissibleSZWord_szLetter_of_pos Nat.one_pos⟩ =
      ⟨szLetter 1, isAdmissibleSZWord_szLetter_of_pos Nat.one_pos⟩ := by
  have hb : (⟨szLetter 1, isAdmissibleSZWord_szLetter_of_pos Nat.one_pos⟩ :
      {w : SZWord // IsAdmissibleSZWord w}) = szBlockEquiv [(1, 0)] := by
    ext1; simp
  rw [hb, szDualWord_szBlockEquiv]; rfl

/-- Duality $\tau$ sends $u_2$ to $u_1 u_0$. -/
theorem szDualWord_szLetter_two :
    szDualWord ⟨szLetter 2, isAdmissibleSZWord_szLetter_of_pos Nat.two_pos⟩ =
      ⟨szLetter 1 * szLetter 0, isAdmissibleSZWord_szLetter_mul_of_pos Nat.one_pos _⟩ := by
  have hb : (⟨szLetter 2, isAdmissibleSZWord_szLetter_of_pos Nat.two_pos⟩ :
      {w : SZWord // IsAdmissibleSZWord w}) = szBlockEquiv [(2, 0)] := by
    ext1; simp
  rw [hb, szDualWord_szBlockEquiv]
  ext1; simp [szDualBlocks]

/-- Duality $\tau$ sends $u_1 u_0$ back to $u_2$. -/
theorem szDualWord_szLetter_one_mul_zero :
    szDualWord ⟨szLetter 1 * szLetter 0, isAdmissibleSZWord_szLetter_mul_of_pos Nat.one_pos _⟩ =
      ⟨szLetter 2, isAdmissibleSZWord_szLetter_of_pos Nat.two_pos⟩ := by
  rw [← szDualWord_szLetter_two]
  exact szDualWord_involutive _

/-- Explicit basis expansion of $\tau(u_2 \ast u_1) = u_1 u_1 u_0 + u_1 u_0 u_1 + u_1 u_0^2$ in
`AdmissibleSZAlgebra`. -/
theorem szDualAlg_mul_u2_u1 :
    let u₁ : {w : SZWord // IsAdmissibleSZWord w} :=
      ⟨szLetter 1, isAdmissibleSZWord_szLetter_of_pos Nat.one_pos⟩
    let u₂ : {w : SZWord // IsAdmissibleSZWord w} :=
      ⟨szLetter 2, isAdmissibleSZWord_szLetter_of_pos Nat.two_pos⟩
    let w₁₁₀ : {w : SZWord // IsAdmissibleSZWord w} :=
      ⟨szLetter 1 * szLetter 1 * szLetter 0,
        by rw [mul_assoc]; exact isAdmissibleSZWord_szLetter_mul_of_pos Nat.one_pos _⟩
    let w₁₀₁ : {w : SZWord // IsAdmissibleSZWord w} :=
      ⟨szLetter 1 * szLetter 0 * szLetter 1,
        by rw [mul_assoc]; exact isAdmissibleSZWord_szLetter_mul_of_pos Nat.one_pos _⟩
    let w₁₀₀ : {w : SZWord // IsAdmissibleSZWord w} :=
      ⟨szLetter 1 * szLetter 0 ^ 2, isAdmissibleSZWord_szLetter_mul_of_pos Nat.one_pos _⟩
    szDualAlg (admissibleWordAlg u₂ * admissibleWordAlg u₁) =
      admissibleWordAlg w₁₁₀ + admissibleWordAlg w₁₀₁ + admissibleWordAlg w₁₀₀ := by
  intro u₁ u₂ w₁₁₀ w₁₀₁ w₁₀₀
  ext1; apply SZStuffleAlgebra.ext
  have hstuf : (admissibleWordAlg u₂ * admissibleWordAlg u₁).val.toRaw =
      MonoidAlgebra.single (szLetter 2 * szLetter 1) (1 : ℚ) +
        MonoidAlgebra.single (szLetter 1 * szLetter 2) (1 : ℚ) +
        MonoidAlgebra.single (szLetter 3) (1 : ℚ) := by
    change szStuffle (MonoidAlgebra.single (szLetter 2) 1)
      (MonoidAlgebra.single (szLetter 1) 1) = _
    have hw : wordStuffle (szLetter 2) (szLetter 1) =
        [szLetter 2 * szLetter 1, szLetter 1 * szLetter 2, szLetter 3] := by
      simpa using wordStuffle_szLetter_mul 2 1 1 1
    rw [szStuffle_single, mul_one, one_smul, hw]; simp [add_assoc]
  have hd1 : szDualWord ⟨szLetter 2 * szLetter 1,
      isAdmissibleSZWord_szLetter_mul_of_pos Nat.two_pos _⟩ = szBlockEquiv [(1, 0), (1, 1)] := by
    rw [show (⟨_, _⟩ : {w // IsAdmissibleSZWord w}) = szBlockEquiv [(2, 0), (1, 0)] by ext1; simp,
      szDualWord_szBlockEquiv]; rfl
  have hd2 : szDualWord ⟨szLetter 1 * szLetter 2,
      isAdmissibleSZWord_szLetter_mul_of_pos Nat.one_pos _⟩ = szBlockEquiv [(1, 1), (1, 0)] := by
    rw [show (⟨_, _⟩ : {w // IsAdmissibleSZWord w}) = szBlockEquiv [(1, 0), (2, 0)] by ext1; simp,
      szDualWord_szBlockEquiv]; rfl
  have hd3 : szDualWord ⟨szLetter 3, isAdmissibleSZWord_szLetter_of_pos (by decide)⟩ =
      szBlockEquiv [(1, 2)] := by
    rw [show (⟨_, _⟩ : {w // IsAdmissibleSZWord w}) = szBlockEquiv [(3, 0)] by ext1; simp,
      szDualWord_szBlockEquiv]; rfl
  change szDualRaw (admissibleWordAlg u₂ * admissibleWordAlg u₁).val.toRaw =
    MonoidAlgebra.single w₁₁₀.val 1 + MonoidAlgebra.single w₁₀₁.val 1 +
      MonoidAlgebra.single w₁₀₀.val 1
  rw [hstuf, map_add, map_add,
    szDualRaw_single, dite_eq_left (isAdmissibleSZWord_szLetter_mul_of_pos Nat.two_pos _), hd1,
    szDualRaw_single, dite_eq_left (isAdmissibleSZWord_szLetter_mul_of_pos Nat.one_pos _), hd2,
    szDualRaw_single, dite_eq_left (isAdmissibleSZWord_szLetter_of_pos (by decide)), hd3]
  simp [w₁₁₀, w₁₀₁, w₁₀₀, szWordOfBlocks_cons, pow_two, mul_assoc]

/-- Explicit basis expansion of
$\tau(u_2) \ast \tau(u_1) = 2 u_1 u_1 u_0 + u_1 u_0 u_1 + u_1 u_1 + u_2 u_0$ in
`AdmissibleSZAlgebra`. -/
theorem szDualAlg_u2_mul_szDualAlg_u1 :
    let u₁ : {w : SZWord // IsAdmissibleSZWord w} :=
      ⟨szLetter 1, isAdmissibleSZWord_szLetter_of_pos Nat.one_pos⟩
    let u₂ : {w : SZWord // IsAdmissibleSZWord w} :=
      ⟨szLetter 2, isAdmissibleSZWord_szLetter_of_pos Nat.two_pos⟩
    let w₁₁₀ : {w : SZWord // IsAdmissibleSZWord w} :=
      ⟨szLetter 1 * szLetter 1 * szLetter 0,
        by rw [mul_assoc]; exact isAdmissibleSZWord_szLetter_mul_of_pos Nat.one_pos _⟩
    let w₁₀₁ : {w : SZWord // IsAdmissibleSZWord w} :=
      ⟨szLetter 1 * szLetter 0 * szLetter 1,
        by rw [mul_assoc]; exact isAdmissibleSZWord_szLetter_mul_of_pos Nat.one_pos _⟩
    let w₁₁ : {w : SZWord // IsAdmissibleSZWord w} :=
      ⟨szLetter 1 * szLetter 1, isAdmissibleSZWord_szLetter_mul_of_pos Nat.one_pos _⟩
    let w₂₀ : {w : SZWord // IsAdmissibleSZWord w} :=
      ⟨szLetter 2 * szLetter 0, isAdmissibleSZWord_szLetter_mul_of_pos Nat.two_pos _⟩
    szDualAlg (admissibleWordAlg u₂) * szDualAlg (admissibleWordAlg u₁) =
      (2 : ℚ) • admissibleWordAlg w₁₁₀ + admissibleWordAlg w₁₀₁ +
        admissibleWordAlg w₁₁ + admissibleWordAlg w₂₀ := by
  intro u₁ u₂ w₁₁₀ w₁₀₁ w₁₁ w₂₀
  let u₁₀ : {w : SZWord // IsAdmissibleSZWord w} :=
    ⟨szLetter 1 * szLetter 0, isAdmissibleSZWord_szLetter_mul_of_pos Nat.one_pos _⟩
  rw [szDualAlg_admissibleWordAlg, szDualAlg_admissibleWordAlg,
    show szDualWord u₂ = u₁₀ from szDualWord_szLetter_two,
    show szDualWord u₁ = u₁ from szDualWord_szLetter_one]
  ext1; apply SZStuffleAlgebra.ext
  change szStuffle (MonoidAlgebra.single (szLetter 1 * szLetter 0) 1)
      (MonoidAlgebra.single (szLetter 1) 1) =
    (2 : ℚ) • MonoidAlgebra.single w₁₁₀.val 1 + MonoidAlgebra.single w₁₀₁.val 1 +
      MonoidAlgebra.single w₁₁.val 1 + MonoidAlgebra.single w₂₀.val 1
  have h1 := wordStuffle_szLetter_mul 1 1 (szLetter 0) 1
  have h0 := wordStuffle_szLetter_mul 0 1 1 1
  simp only [mul_one, wordStuffle_one_left, wordStuffle_one_right, zero_add] at h1 h0
  rw [szStuffle_single, mul_one, one_smul, h1, h0]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.sum_cons,
    List.sum_nil, add_zero, mul_one, w₁₁₀, w₁₀₁, w₁₁, w₂₀, mul_assoc]
  rw [two_smul (R := ℚ)]; abel

/-- Concrete non-multiplicativity witness $\tau(u_2 \ast u_1) \ne \tau(u_2) \ast \tau(u_1)$. -/
theorem szDualAlg_mul_u2_u1_ne :
    let u₁ : {w : SZWord // IsAdmissibleSZWord w} :=
      ⟨szLetter 1, isAdmissibleSZWord_szLetter_of_pos Nat.one_pos⟩
    let u₂ : {w : SZWord // IsAdmissibleSZWord w} :=
      ⟨szLetter 2, isAdmissibleSZWord_szLetter_of_pos Nat.two_pos⟩
    szDualAlg (admissibleWordAlg u₂ * admissibleWordAlg u₁) ≠
      szDualAlg (admissibleWordAlg u₂) * szDualAlg (admissibleWordAlg u₁) := by
  intro u₁ u₂ h
  have hcoeff := congrArg
    (fun z : AdmissibleSZAlgebra ↦ z.val.toRaw.coeff (szLetter 1 * szLetter 0 ^ 2)) h
  rw [szDualAlg_mul_u2_u1, szDualAlg_u2_mul_szDualAlg_u1] at hcoeff
  have h110 : szLetter 1 * szLetter 1 * szLetter 0 ≠ szLetter 1 * szLetter 0 ^ 2 := fun heq ↦ by
    have := congrArg FreeMonoid.toList heq; simp [szLetter_def, pow_two] at this
  have h101 : szLetter 1 * szLetter 0 * szLetter 1 ≠ szLetter 1 * szLetter 0 ^ 2 := fun heq ↦ by
    have := congrArg FreeMonoid.toList heq; simp [szLetter_def, pow_two] at this
  have h11 : szLetter 1 * szLetter 1 ≠ szLetter 1 * szLetter 0 ^ 2 := fun heq ↦ by
    have := congrArg wordLen heq; simp [pow_two] at this
  have h20 : szLetter 2 * szLetter 0 ≠ szLetter 1 * szLetter 0 ^ 2 := fun heq ↦ by
    have := congrArg wordLen heq; simp [pow_two] at this
  simp [admissibleWordAlg, MonoidAlgebra.coeff_single, h110, h101, h11, h20] at hcoeff

/-- Duality $\tau$ is not a stuffle algebra homomorphism on `AdmissibleSZAlgebra`: for instance,
$\tau(u_2 * u_1) \ne \tau(u_2) * \tau(u_1)$. -/
theorem exists_szDualAlg_mul_ne :
    ∃ x y : AdmissibleSZAlgebra, szDualAlg (x * y) ≠ szDualAlg x * szDualAlg y :=
  ⟨admissibleWordAlg ⟨szLetter 2, isAdmissibleSZWord_szLetter_of_pos Nat.two_pos⟩,
    admissibleWordAlg ⟨szLetter 1, isAdmissibleSZWord_szLetter_of_pos Nat.one_pos⟩,
    szDualAlg_mul_u2_u1_ne⟩

end Duality

end SchlesingerZudilin
