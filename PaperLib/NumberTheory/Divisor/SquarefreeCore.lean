module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Squarefree
public import TauCeti.Data.Rat.SquarefreePart

/-!
# Canonical Square-Free Decompositions and Partitions of Real Square Roots

Every positive integer $n$ admits a unique factorization $n = b(n)^2 a(n)$ into a positive
square-root multiplicity $b(n)$ and a square-free core $a(n)$, extended at $n = 0$ by
$b(0) = 0$ and $a(0) = 1$. Grouping $\{1, \dots, N\}$ by square-free core partitions the set of
real square roots $\{\sqrt{1}, \dots, \sqrt{N}\}$ into pairwise disjoint families of positive
integer multiples of $\sqrt{\ell}$ indexed by square-free integers $\ell \in \{1, \dots, N\}$.

## Main definitions

- `PaperLib.Nat.sqfreeRoot`: largest square factor root $b(n) = \max\{k \le n : k^2 \mid n\}$.
- `PaperLib.Nat.sqfreeCore`: canonical square-free core $a(n)$, equal to $1$ at $0$ and
  $n / b(n)^2$ for $n > 0$.
- `PaperLib.Nat.sqfreeCoresUpTo`: finite set of square-free cores appearing in $\{1, \dots, N\}$.
- `PaperLib.Nat.sqfreeMultiplicityFinset`: positive multiplicities $k$ with $k^2 \ell \le N$
  attached to a square-free core $\ell$.
- `PaperLib.Real.sqrtMultiplesFinset`: finite set of real multiples $k\sqrt{\ell}$ indexed by
  `PaperLib.Nat.sqfreeMultiplicityFinset N l`.

## Main results

- `PaperLib.Nat.sqfreeRoot_sq_mul_sqfreeCore`, `PaperLib.Nat.squarefree_sqfreeCore`,
  `PaperLib.Nat.sq_mul_squarefree_iff`: existence, square-freeness, and uniqueness of the
  decomposition $n = b(n)^2 a(n)$.
- `PaperLib.Nat.rat_squarefreePart_natCast`: compatibility with `TauCeti`'s `Rat.squarefreePart` on
  nonzero natural numbers.
- `PaperLib.Nat.sqfreeCoresUpTo_eq_filter_squarefree`: the set of square-free cores in
  $\{1, \dots, N\}$ equals the square-free integers in $\{1, \dots, N\}$.
- `PaperLib.Real.sqrt_natCast_eq_sqfreeRoot_mul_sqrt_sqfreeCore`: $\sqrt{n} = b(n)\sqrt{a(n)}$.
- `PaperLib.Real.pairwiseDisjoint_sqrtMultiplesFinset`,
  `PaperLib.Real.iUnion_sqrtMultiplesFinset_eq_image_sqrt`,
  `PaperLib.Real.disjUnion_sqrtMultiplesFinset_eq_image_sqrt`,
  `PaperLib.Real.biUnion_sqrtMultiplesFinset_eq_image_sqrt`: disjoint partition of
  $\{\sqrt{1}, \dots, \sqrt{N}\}$ by square-free cores.
-/

public section

namespace PaperLib.Nat

/-- Largest natural number $k \le n$ whose square divides $n$, equal to $0$ when $n = 0$. -/
@[expose] def sqfreeRoot (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun k ↦ k ^ 2 ∣ n)).sup id

/-- Explicit `Finset.sup` formula for `PaperLib.Nat.sqfreeRoot`. -/
theorem sqfreeRoot_def (n : ℕ) :
    sqfreeRoot n = ((Finset.range (n + 1)).filter (fun k ↦ k ^ 2 ∣ n)).sup id := by
  rfl

/-- Canonical square-free core of a natural number $n$, equal to $1$ when $n = 0$ and
$n / (\mathrm{sqfreeRoot}(n))^2$ when $n \neq 0$. -/
@[expose] def sqfreeCore (n : ℕ) : ℕ :=
  if n = 0 then 1 else n / (sqfreeRoot n) ^ 2

/-- Explicit conditional quotient formula for `PaperLib.Nat.sqfreeCore`. -/
theorem sqfreeCore_def (n : ℕ) :
    sqfreeCore n = if n = 0 then 1 else n / (sqfreeRoot n) ^ 2 := by
  rfl

/-- The square-root multiplicity of $0$ is $0$. -/
@[simp, grind =]
theorem sqfreeRoot_zero : sqfreeRoot 0 = 0 := by
  decide

/-- The square-free core of $0$ is $1$ by convention. -/
@[simp, grind =]
theorem sqfreeCore_zero : sqfreeCore 0 = 1 := by
  rfl

/-- The square-root multiplicity of $1$ is $1$. -/
@[simp, grind =]
theorem sqfreeRoot_one : sqfreeRoot 1 = 1 := by
  decide

/-- The square-free core of $1$ is $1$. -/
@[simp, grind =]
theorem sqfreeCore_one : sqfreeCore 1 = 1 := by
  decide

/-- If $a$ is square-free and $k^2 \mid b^2 a$, then $k \mid b$. -/
theorem dvd_of_sq_dvd_sq_mul_of_squarefree {b a k : ℕ} (ha : Squarefree a)
    (hk : k ^ 2 ∣ b ^ 2 * a) : k ∣ b := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (pow_ne_zero 2 hb) ha.ne_zero (zero_dvd_iff.mp (by simpa using hk))
  rw [← Nat.factorization_le_iff_dvd hk0 hb]
  intro p
  have h1 := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hk0)
    (mul_ne_zero (pow_ne_zero 2 hb) ha.ne_zero)).mpr hk p
  simp only [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Nat.factorization_mul (pow_ne_zero 2 hb) ha.ne_zero, FunLike.coe_add, Pi.add_apply] at h1
  have h2 := ha.natFactorization_le_one p
  omega

/-- If $b^2 a = n$ with $a$ square-free, then `sqfreeRoot n = b`. -/
theorem sqfreeRoot_eq_of_sq_mul_squarefree {n b a : ℕ} (ha : Squarefree a)
    (h : b ^ 2 * a = n) : sqfreeRoot n = b := by
  rcases eq_or_ne b 0 with rfl | hb
  · subst h
    simp
  · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
    apply le_antisymm
    · refine Finset.sup_le fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      rw [← h] at hk
      exact Nat.le_of_dvd hb_pos (dvd_of_sq_dvd_sq_mul_of_squarefree ha hk.2)
    · refine Finset.le_sup (f := id) ?_
      simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
      refine ⟨?_, ⟨a, h.symm⟩⟩
      calc b ≤ b ^ 2 := Nat.le_self_pow two_ne_zero b
        _ ≤ b ^ 2 * a := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ha.ne_zero)
        _ = n := h

/-- If $b^2 a = n$ with $a$ square-free and $0 < b$, then `sqfreeCore n = a`. -/
theorem sqfreeCore_eq_of_sq_mul_squarefree {n b a : ℕ} (ha : Squarefree a) (hb : 0 < b)
    (h : b ^ 2 * a = n) : sqfreeCore n = a := by
  have hn : n ≠ 0 := by
    rw [← h]
    exact mul_ne_zero (pow_ne_zero 2 hb.ne') ha.ne_zero
  rw [sqfreeCore_def, ite_eq_right_iff.mpr fun h0 ↦ (hn h0).elim,
    sqfreeRoot_eq_of_sq_mul_squarefree ha h, ← h, Nat.mul_div_right _ (pow_pos hb 2)]

/-- Uniqueness of the square-root multiplicity in $b_1^2 a_1 = b_2^2 a_2$ for square-free
$a_1, a_2$. -/
theorem sq_mul_squarefree_unique_left {a₁ a₂ b₁ b₂ : ℕ} (ha₁ : Squarefree a₁)
    (ha₂ : Squarefree a₂) (h : b₁ ^ 2 * a₁ = b₂ ^ 2 * a₂) : b₁ = b₂ := by
  calc b₁ = sqfreeRoot (b₁ ^ 2 * a₁) := (sqfreeRoot_eq_of_sq_mul_squarefree ha₁ rfl).symm
    _ = sqfreeRoot (b₂ ^ 2 * a₂) := by rw [h]
    _ = b₂ := sqfreeRoot_eq_of_sq_mul_squarefree ha₂ rfl

/-- Uniqueness of the square-free factor in $b_1^2 a_1 = b_2^2 a_2$ when $a_1, a_2$ are
square-free and $0 < b_1$. -/
theorem sq_mul_squarefree_unique_right {a₁ a₂ b₁ b₂ : ℕ} (ha₁ : Squarefree a₁)
    (ha₂ : Squarefree a₂) (hb₁ : 0 < b₁) (h : b₁ ^ 2 * a₁ = b₂ ^ 2 * a₂) : a₁ = a₂ := by
  have hb : b₁ = b₂ := sq_mul_squarefree_unique_left ha₁ ha₂ h
  subst hb
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hb₁ 2) h

/-- Canonical square-free factorization
$(\mathrm{sqfreeRoot}(n))^2 \cdot \mathrm{sqfreeCore}(n) = n$ for every natural number $n$. -/
@[simp, grind =]
theorem sqfreeRoot_sq_mul_sqfreeCore (n : ℕ) : (sqfreeRoot n) ^ 2 * sqfreeCore n = n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · obtain ⟨a, b, _, hb, hab, hsq⟩ := Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero hn)
    rw [sqfreeRoot_eq_of_sq_mul_squarefree hsq hab,
      sqfreeCore_eq_of_sq_mul_squarefree hsq hb hab, hab]

/-- For every natural number $n$, `sqfreeCore n` is square-free. -/
theorem squarefree_sqfreeCore (n : ℕ) : Squarefree (sqfreeCore n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [sqfreeCore_zero]
    exact squarefree_one
  · obtain ⟨a, b, _, hb, hab, hsq⟩ := Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero hn)
    rwa [sqfreeCore_eq_of_sq_mul_squarefree hsq hb hab]

/-- The square-free core of any natural number is nonzero. -/
theorem sqfreeCore_ne_zero (n : ℕ) : sqfreeCore n ≠ 0 :=
  (squarefree_sqfreeCore n).ne_zero

/-- The square-free core of any natural number is strictly positive. -/
theorem sqfreeCore_pos (n : ℕ) : 0 < sqfreeCore n :=
  Nat.pos_of_ne_zero (sqfreeCore_ne_zero n)

/-- For every positive natural number $n$, `sqfreeRoot n` is strictly positive. -/
theorem sqfreeRoot_pos {n : ℕ} (hn : 0 < n) : 0 < sqfreeRoot n := by
  obtain ⟨a, b, _, hb, hab, hsq⟩ := Nat.sq_mul_squarefree_of_pos hn
  rwa [sqfreeRoot_eq_of_sq_mul_squarefree hsq hab]

/-- The square-root multiplicity vanishes if and only if $n = 0$. -/
@[simp]
theorem sqfreeRoot_eq_zero_iff {n : ℕ} : sqfreeRoot n = 0 ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hn
  exact (sqfreeRoot_pos (Nat.pos_of_ne_zero hn)).ne' h

/-- For every natural number $n$, `sqfreeRoot n ≤ n`. -/
theorem sqfreeRoot_le (n : ℕ) : sqfreeRoot n ≤ n := by
  calc sqfreeRoot n
    _ ≤ (sqfreeRoot n) ^ 2 := Nat.le_self_pow two_ne_zero _
    _ ≤ (sqfreeRoot n) ^ 2 * sqfreeCore n := Nat.le_mul_of_pos_right _ (sqfreeCore_pos n)
    _ = n := sqfreeRoot_sq_mul_sqfreeCore n

/-- For every positive natural number $n$, `sqfreeCore n ≤ n`. -/
theorem sqfreeCore_le {n : ℕ} (hn : 0 < n) : sqfreeCore n ≤ n := by
  conv_rhs => rw [← sqfreeRoot_sq_mul_sqfreeCore n]
  exact Nat.le_mul_of_pos_left _ (pow_pos (sqfreeRoot_pos hn) 2)

/-- Extracting `sqfreeRoot` from $b^2 a$ when $a$ is square-free yields $b$. -/
@[simp, grind =]
theorem sqfreeRoot_sq_mul_of_squarefree {a : ℕ} (b : ℕ) (ha : Squarefree a) :
    sqfreeRoot (b ^ 2 * a) = b :=
  sqfreeRoot_eq_of_sq_mul_squarefree ha rfl

/-- Extracting `sqfreeCore` from $b^2 a$ when $a$ is square-free and $0 < b$ yields $a$. -/
theorem sqfreeCore_sq_mul_of_squarefree {a b : ℕ} (ha : Squarefree a) (hb : 0 < b) :
    sqfreeCore (b ^ 2 * a) = a :=
  sqfreeCore_eq_of_sq_mul_squarefree ha hb rfl

/-- A square-free natural number has `sqfreeRoot` equal to $1$. -/
theorem sqfreeRoot_of_squarefree {a : ℕ} (ha : Squarefree a) : sqfreeRoot a = 1 := by
  simpa using sqfreeRoot_sq_mul_of_squarefree 1 ha

/-- A square-free natural number is equal to its own `sqfreeCore`. -/
theorem sqfreeCore_of_squarefree {a : ℕ} (ha : Squarefree a) : sqfreeCore a = a := by
  simpa using sqfreeCore_sq_mul_of_squarefree ha Nat.one_pos

/-- Characterization of the square-free decomposition of a positive natural number $n$. -/
theorem sq_mul_squarefree_iff {n a b : ℕ} (hn : 0 < n) :
    (0 < b ∧ Squarefree a ∧ b ^ 2 * a = n) ↔ a = sqfreeCore n ∧ b = sqfreeRoot n := by
  refine ⟨fun ⟨hb, ha, h⟩ ↦ ⟨(sqfreeCore_eq_of_sq_mul_squarefree ha hb h).symm,
    (sqfreeRoot_eq_of_sq_mul_squarefree ha h).symm⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact ⟨sqfreeRoot_pos hn, squarefree_sqfreeCore n, sqfreeRoot_sq_mul_sqfreeCore n⟩

/-- For any nonzero natural number $n$, the rational square-free part `(n : ℚ).squarefreePart`
coincides with `(sqfreeCore n : ℤ)`. -/
theorem rat_squarefreePart_natCast {n : ℕ} (hn : n ≠ 0) :
    (n : ℚ).squarefreePart = (sqfreeCore n : ℤ) := by
  refine (Rat.squarefreePart_eq_iff (Int.squarefree_natCast.mpr (squarefree_sqfreeCore n))).mpr
    ⟨sqfreeRoot n, Nat.cast_ne_zero.mpr (sqfreeRoot_pos (Nat.pos_of_ne_zero hn)).ne', ?_⟩
  conv_lhs => rw [← sqfreeRoot_sq_mul_sqfreeCore n]
  push_cast
  ring

/-- Finite set of square-free cores of positive integers in $\{1, \dots, N\}$. -/
@[expose] def sqfreeCoresUpTo (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).image sqfreeCore

/-- Explicit `Finset.image` formula for `PaperLib.Nat.sqfreeCoresUpTo`. -/
theorem sqfreeCoresUpTo_def (N : ℕ) :
    sqfreeCoresUpTo N = (Finset.Icc 1 N).image sqfreeCore := by
  rfl

/-- Membership in `sqfreeCoresUpTo N` via a witness in `Finset.Icc 1 N`. -/
@[grind =]
theorem mem_sqfreeCoresUpTo_iff {N l : ℕ} :
    l ∈ sqfreeCoresUpTo N ↔ ∃ n ∈ Finset.Icc 1 N, sqfreeCore n = l := by
  rw [sqfreeCoresUpTo_def]
  exact Finset.mem_image

/-- The square-free cores appearing up to $N$ are precisely the square-free integers in
$\{1, \dots, N\}$. -/
theorem sqfreeCoresUpTo_eq_filter_squarefree (N : ℕ) :
    sqfreeCoresUpTo N = (Finset.Icc 1 N).filter Squarefree := by
  ext l
  simp only [mem_sqfreeCoresUpTo_iff, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨?_, fun ⟨⟨hl1, hlN⟩, hsq⟩ ↦ ⟨l, ⟨hl1, hlN⟩, sqfreeCore_of_squarefree hsq⟩⟩
  rintro ⟨n, ⟨hn1, hnN⟩, rfl⟩
  exact ⟨⟨sqfreeCore_pos n, (sqfreeCore_le hn1).trans hnN⟩, squarefree_sqfreeCore n⟩

/-- An integer $\ell$ lies in `sqfreeCoresUpTo N` if and only if $1 \le \ell \le N$ and $\ell$ is
square-free. -/
theorem mem_sqfreeCoresUpTo_iff_squarefree {N l : ℕ} :
    l ∈ sqfreeCoresUpTo N ↔ 1 ≤ l ∧ l ≤ N ∧ Squarefree l := by
  rw [sqfreeCoresUpTo_eq_filter_squarefree, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- Every element of `sqfreeCoresUpTo N` is square-free. -/
theorem squarefree_of_mem_sqfreeCoresUpTo {N l : ℕ} (hl : l ∈ sqfreeCoresUpTo N) :
    Squarefree l :=
  (mem_sqfreeCoresUpTo_iff_squarefree.mp hl).2.2

/-- Every element of `sqfreeCoresUpTo N` is strictly positive. -/
theorem pos_of_mem_sqfreeCoresUpTo {N l : ℕ} (hl : l ∈ sqfreeCoresUpTo N) : 0 < l :=
  (mem_sqfreeCoresUpTo_iff_squarefree.mp hl).1

/-- Every element of `sqfreeCoresUpTo N` is at most $N$. -/
theorem le_of_mem_sqfreeCoresUpTo {N l : ℕ} (hl : l ∈ sqfreeCoresUpTo N) : l ≤ N :=
  (mem_sqfreeCoresUpTo_iff_squarefree.mp hl).2.1

/-- For every $n \in \{1, \dots, N\}$, `sqfreeCore n` belongs to `sqfreeCoresUpTo N`. -/
theorem sqfreeCore_mem_sqfreeCoresUpTo {N n : ℕ} (hn : n ∈ Finset.Icc 1 N) :
    sqfreeCore n ∈ sqfreeCoresUpTo N := by
  rw [sqfreeCoresUpTo_def]
  exact Finset.mem_image_of_mem sqfreeCore hn

/-- Finite set of square-root multiplicities `sqfreeRoot n` for $n \in \{1, \dots, N\}$ having
`sqfreeCore n = l`. -/
@[expose] def sqfreeMultiplicityFinset (N l : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 N).filter (fun n ↦ sqfreeCore n = l)).image sqfreeRoot

/-- Explicit filtered-image formula for `PaperLib.Nat.sqfreeMultiplicityFinset`. -/
theorem sqfreeMultiplicityFinset_def (N l : ℕ) :
    sqfreeMultiplicityFinset N l =
      ((Finset.Icc 1 N).filter (fun n ↦ sqfreeCore n = l)).image sqfreeRoot := by
  rfl

/-- Arithmetic characterization of membership in `sqfreeMultiplicityFinset N l`: $\ell$ is
square-free, $0 < k$, and $k^2 \ell \le N$. -/
@[grind =]
theorem mem_sqfreeMultiplicityFinset_iff {N l k : ℕ} :
    k ∈ sqfreeMultiplicityFinset N l ↔ Squarefree l ∧ 0 < k ∧ k ^ 2 * l ≤ N := by
  simp only [sqfreeMultiplicityFinset_def, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro ⟨n, ⟨⟨hn1, hnN⟩, rfl⟩, rfl⟩
    refine ⟨squarefree_sqfreeCore n, sqfreeRoot_pos hn1, ?_⟩
    rwa [sqfreeRoot_sq_mul_sqfreeCore]
  · rintro ⟨hl, hk, hkN⟩
    refine ⟨k ^ 2 * l, ⟨⟨?_, hkN⟩, sqfreeCore_sq_mul_of_squarefree hl hk⟩,
      sqfreeRoot_sq_mul_of_squarefree k hl⟩
    exact Nat.mul_pos (pow_pos hk 2) (Nat.pos_of_ne_zero hl.ne_zero)

/-- If `sqfreeMultiplicityFinset N l` is nonempty (witnessed by $k$), then $\ell$ is
square-free. -/
theorem squarefree_of_mem_sqfreeMultiplicityFinset {N l k : ℕ}
    (hk : k ∈ sqfreeMultiplicityFinset N l) : Squarefree l :=
  (mem_sqfreeMultiplicityFinset_iff.mp hk).1

/-- Every multiplicity $k \in \mathrm{sqfreeMultiplicityFinset}(N, \ell)$ is strictly positive. -/
theorem pos_of_mem_sqfreeMultiplicityFinset {N l k : ℕ}
    (hk : k ∈ sqfreeMultiplicityFinset N l) : 0 < k :=
  (mem_sqfreeMultiplicityFinset_iff.mp hk).2.1

/-- For every $k \in \mathrm{sqfreeMultiplicityFinset}(N, \ell)$, the product $k^2 \ell$ lies in
$\{1, \dots, N\}$. -/
theorem sq_mul_mem_Icc_of_mem_sqfreeMultiplicityFinset {N l k : ℕ}
    (hk : k ∈ sqfreeMultiplicityFinset N l) : k ^ 2 * l ∈ Finset.Icc 1 N := by
  obtain ⟨hl, hk_pos, hkN⟩ := mem_sqfreeMultiplicityFinset_iff.mp hk
  exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (pow_pos hk_pos 2) (Nat.pos_of_ne_zero hl.ne_zero), hkN⟩

/-- For every $n \in \{1, \dots, N\}$, `sqfreeRoot n` belongs to
`sqfreeMultiplicityFinset N (sqfreeCore n)`. -/
theorem sqfreeRoot_mem_sqfreeMultiplicityFinset {N n : ℕ} (hn : n ∈ Finset.Icc 1 N) :
    sqfreeRoot n ∈ sqfreeMultiplicityFinset N (sqfreeCore n) := by
  simp only [sqfreeMultiplicityFinset_def, Finset.mem_image, Finset.mem_filter]
  exact ⟨n, ⟨hn, rfl⟩, rfl⟩

end PaperLib.Nat

namespace PaperLib.Real

/-- Every real square root $\sqrt{n}$ of a natural number factors as
$\mathrm{sqfreeRoot}(n) \cdot \sqrt{\mathrm{sqfreeCore}(n)}$. -/
theorem sqrt_natCast_eq_sqfreeRoot_mul_sqrt_sqfreeCore (n : ℕ) :
    √(n : ℝ) = (Nat.sqfreeRoot n : ℝ) * √(Nat.sqfreeCore n : ℝ) := by
  conv_lhs => rw [← Nat.sqfreeRoot_sq_mul_sqfreeCore n]
  push_cast
  rw [Real.sqrt_mul (sq_nonneg (Nat.sqfreeRoot n : ℝ)),
    Real.sqrt_sq (Nat.cast_nonneg (Nat.sqfreeRoot n))]

/-- Finite set of real multiples $k \sqrt{\ell}$ indexed by
$k \in \mathrm{sqfreeMultiplicityFinset}(N, \ell)$. -/
noncomputable def sqrtMultiplesFinset (N l : ℕ) : Finset ℝ := by
  classical
  exact (Nat.sqfreeMultiplicityFinset N l).image (fun k : ℕ ↦ (k : ℝ) * √(l : ℝ))

/-- Membership characterization for `PaperLib.Real.sqrtMultiplesFinset`. -/
@[grind =]
theorem mem_sqrtMultiplesFinset_iff {N l : ℕ} {x : ℝ} :
    x ∈ sqrtMultiplesFinset N l ↔
      ∃ k ∈ Nat.sqfreeMultiplicityFinset N l, (k : ℝ) * √(l : ℝ) = x := by
  classical
  simp [sqrtMultiplesFinset]

/-- Distinct indices $\ell_1 \neq \ell_2$ yield disjoint finite sets of real square-root
multiples. -/
theorem disjoint_sqrtMultiplesFinset {N l₁ l₂ : ℕ} (hne : l₁ ≠ l₂) :
    Disjoint (sqrtMultiplesFinset N l₁) (sqrtMultiplesFinset N l₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases mem_sqrtMultiplesFinset_iff.mp hx₁ with ⟨k₁, hk₁, rfl⟩
  rcases mem_sqrtMultiplesFinset_iff.mp hx₂ with ⟨k₂, hk₂, h_eq⟩
  have hl₁ := Nat.squarefree_of_mem_sqfreeMultiplicityFinset hk₁
  have hk₁_pos := Nat.pos_of_mem_sqfreeMultiplicityFinset hk₁
  have hl₂ := Nat.squarefree_of_mem_sqfreeMultiplicityFinset hk₂
  have hsq : ((k₁ ^ 2 * l₁ : ℕ) : ℝ) = ((k₂ ^ 2 * l₂ : ℕ) : ℝ) := by
    push_cast
    calc (k₁ : ℝ) ^ 2 * (l₁ : ℝ)
      _ = ((k₁ : ℝ) * √(l₁ : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg l₁)]
      _ = ((k₂ : ℝ) * √(l₂ : ℝ)) ^ 2 := by rw [h_eq]
      _ = (k₂ : ℝ) ^ 2 * (l₂ : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg l₂)]
  exact hne (Nat.sq_mul_squarefree_unique_right hl₁ hl₂ hk₁_pos (Nat.cast_injective hsq))

/-- The family `sqrtMultiplesFinset N` is pairwise disjoint on `PaperLib.Nat.sqfreeCoresUpTo N`. -/
theorem pairwiseDisjoint_sqrtMultiplesFinset (N : ℕ) :
    (Nat.sqfreeCoresUpTo N : Set ℕ).PairwiseDisjoint (sqrtMultiplesFinset N) :=
  fun _ _ _ _ hne ↦ disjoint_sqrtMultiplesFinset hne

/-- Set-theoretic partition of $\{\sqrt{1}, \dots, \sqrt{N}\}$ across square-free cores up to
$N$. -/
theorem iUnion_sqrtMultiplesFinset_eq_image_sqrt (N : ℕ) :
    (⋃ l ∈ Nat.sqfreeCoresUpTo N, (sqrtMultiplesFinset N l : Set ℝ)) =
      (fun n : ℕ ↦ √(n : ℝ)) '' (Finset.Icc 1 N : Set ℕ) := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_coe, Nat.mem_sqfreeCoresUpTo_iff,
    mem_sqrtMultiplesFinset_iff, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨l, _, k, hk, rfl⟩
    refine ⟨k ^ 2 * l, Nat.sq_mul_mem_Icc_of_mem_sqfreeMultiplicityFinset hk, ?_⟩
    rw [sqrt_natCast_eq_sqfreeRoot_mul_sqrt_sqfreeCore,
      Nat.sqfreeRoot_sq_mul_of_squarefree k (Nat.squarefree_of_mem_sqfreeMultiplicityFinset hk),
      Nat.sqfreeCore_sq_mul_of_squarefree (Nat.squarefree_of_mem_sqfreeMultiplicityFinset hk)
        (Nat.pos_of_mem_sqfreeMultiplicityFinset hk)]
  · rintro ⟨n, hn, rfl⟩
    exact ⟨Nat.sqfreeCore n, ⟨n, hn, rfl⟩, Nat.sqfreeRoot n,
      Nat.sqfreeRoot_mem_sqfreeMultiplicityFinset hn,
      (sqrt_natCast_eq_sqfreeRoot_mul_sqrt_sqfreeCore n).symm⟩

/-- Disjoint `Finset` union of `sqrtMultiplesFinset N` over `PaperLib.Nat.sqfreeCoresUpTo N` equals
the image of `Finset.Icc 1 N` under $n \mapsto \sqrt{n}$. -/
theorem disjUnion_sqrtMultiplesFinset_eq_image_sqrt [DecidableEq ℝ] (N : ℕ) :
    (Nat.sqfreeCoresUpTo N).disjiUnion (sqrtMultiplesFinset N)
      (pairwiseDisjoint_sqrtMultiplesFinset N) =
      (Finset.Icc 1 N).image (fun n : ℕ ↦ √(n : ℝ)) := by
  rw [← Finset.coe_inj, Finset.coe_disjiUnion, Finset.coe_image,
    ← iUnion_sqrtMultiplesFinset_eq_image_sqrt]
  rfl

/-- Indexed `Finset.biUnion` of `sqrtMultiplesFinset N` over `PaperLib.Nat.sqfreeCoresUpTo N` equals
the image of `Finset.Icc 1 N` under $n \mapsto \sqrt{n}$. -/
theorem biUnion_sqrtMultiplesFinset_eq_image_sqrt [DecidableEq ℝ] (N : ℕ) :
    (Nat.sqfreeCoresUpTo N).biUnion (sqrtMultiplesFinset N) =
      (Finset.Icc 1 N).image (fun n : ℕ ↦ √(n : ℝ)) := by
  rw [← Finset.disjiUnion_eq_biUnion _ _ (pairwiseDisjoint_sqrtMultiplesFinset N),
    disjUnion_sqrtMultiplesFinset_eq_image_sqrt]

end PaperLib.Real
