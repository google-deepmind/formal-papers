module

public import PaperLib.Algebra.HomLie.Solvable

/-!
# Lower Central Series and Nilpotent Hom-Lie Algebras

Theory of the lower central series, nilpotency, nilpotency class, and central series for
multiplicative Hom-Lie algebras over an arbitrary commutative ring `R`.

## Main declarations

- `HomLieIdeal.bracketTop`: the Hom-Lie ideal `[L, I]` for a Hom-Lie ideal `I` in a
  multiplicative Hom-Lie algebra.
- `HomLieAlgebra.lowerCentralSeries`: the lower central series `L^i` of a multiplicative
  Hom-Lie algebra, satisfying `L^(i) ≤ L^i` and `L^{i+1} ≤ L^i`.
- `HomLieAlgebra.IsNilpotent`, `HomLieAlgebra.IsNilpotentOfClass`,
  `HomLieAlgebra.IsNilpotentOfClassLe`: nilpotency and exact/bounded nilpotency class.
- `HomLieAlgebra.DescendingSeries.IsCentral`, `HomLieAlgebra.IsCentralSeries`: finite and
  infinite central series, minimality of `lowerCentralSeries`, and central-series
  characterization of nilpotency.
- `HomLieAlgebra.lowerCentralSeries_map`, `HomLieEquiv.isNilpotentOfClass_iff`,
  `HomLieAlgebra.IsNilpotentOfClassLe.subalgebra`,
  `HomLieAlgebra.IsNilpotentOfClassLe.quotient`, `HomLieAlgebra.lowerCentralSeries_prod`,
  `HomLieAlgebra.isNilpotentOfClass_prod`, `HomLieAlgebra.IsNilpotent.isSolvable`:
  functoriality, subalgebras, quotients, direct products (exact class `max k m`), and
  nilpotency implies solvability.

## References

* Shadi Shaqaqha, Nadeen Kdaisat, *Extraction Algorithm of Hom-Lie Algebras Based on Solvable
  and Nilpotent Groups*, arXiv:2303.14826 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open PaperLib

universe u v w

/-! ### 1. Lower Central Series -/

namespace HomLieIdeal

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]
variable {H : HomLieAlgebra R L} [H.IsMultiplicative]

/-- The Hom-Lie ideal `[L, I]` for a Hom-Lie ideal `I` of a multiplicative Hom-Lie algebra
`H`. -/
def bracketTop (I : HomLieIdeal H) : HomLieIdeal H where
  toSubmodule := _root_.HomLieAlgebra.bracketSubmodule H ⊤ I.toSubmodule
  twist_mem' {x} hx := _root_.HomLieAlgebra.bracketSubmodule_twist_le H le_top
    (Submodule.map_le_iff_le_comap.mpr fun _ hb ↦ I.twist_mem hb)
    (Submodule.mem_map_of_mem hx)
  bracket_mem_left' {x y} hx := by
    have hxI : x ∈ I := (_root_.HomLieAlgebra.bracketSubmodule_ideal_le_inf H ⊤ I hx).2
    change H.bracket x y ∈ _root_.HomLieAlgebra.bracketSubmodule H ⊤ I.toSubmodule
    rw [H.bracket_skew]
    exact neg_mem (_root_.HomLieAlgebra.bracket_mem_bracketSubmodule H trivial hxI)

/-- Underlying submodule of `I.bracketTop`. -/
@[simp]
theorem bracketTop_toSubmodule (I : HomLieIdeal H) :
    I.bracketTop.toSubmodule = _root_.HomLieAlgebra.bracketSubmodule H ⊤ I.toSubmodule := rfl

/-- `[L, I] ≤ I`. -/
theorem bracketTop_le (I : HomLieIdeal H) : I.bracketTop ≤ I :=
  (_root_.HomLieAlgebra.bracketSubmodule_le_iff H).mpr fun _ _ _ hy ↦ I.bracket_mem_right hy

/-- Monotonicity of `HomLieIdeal.bracketTop`. -/
theorem bracketTop_mono {I J : HomLieIdeal H} (h : I ≤ J) : I.bracketTop ≤ J.bracketTop :=
  _root_.HomLieAlgebra.bracketSubmodule_mono H le_rfl h

end HomLieIdeal

namespace HomLieAlgebra

section LowerCentralSeries

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

/-- The *lower central series* `L^i` of a multiplicative Hom-Lie algebra `H`, defined by
`L^0 = L` and `L^{i+1} = [L, L^i]`. -/
def lowerCentralSeries (H : HomLieAlgebra R L) [H.IsMultiplicative] : ℕ → HomLieIdeal H
  | 0 => ⊤
  | i + 1 => (lowerCentralSeries H i).bracketTop

/-- `L^0 = ⊤`. -/
@[simp, grind =]
theorem lowerCentralSeries_zero (H : HomLieAlgebra R L) [H.IsMultiplicative] :
    lowerCentralSeries H 0 = ⊤ := rfl

/-- `L^{i+1} = [L, L^i]`. -/
@[simp, grind =]
theorem lowerCentralSeries_succ (H : HomLieAlgebra R L) [H.IsMultiplicative] (i : ℕ) :
    lowerCentralSeries H (i + 1) = (lowerCentralSeries H i).bracketTop := rfl

/-- Underlying submodule of `L^{i+1}`. -/
@[simp]
theorem lowerCentralSeries_succ_toSubmodule (H : HomLieAlgebra R L) [H.IsMultiplicative]
    (i : ℕ) :
    (lowerCentralSeries H (i + 1)).toSubmodule =
      bracketSubmodule H ⊤ (lowerCentralSeries H i).toSubmodule := rfl

/-- `L^{i+1} ≤ L^i`. -/
theorem lowerCentralSeries_succ_le (H : HomLieAlgebra R L) [H.IsMultiplicative] (i : ℕ) :
    lowerCentralSeries H (i + 1) ≤ lowerCentralSeries H i :=
  (lowerCentralSeries H i).bracketTop_le

/-- The lower central series is antitone: `i ≤ j → L^j ≤ L^i`. -/
theorem lowerCentralSeries_antitone (H : HomLieAlgebra R L) [H.IsMultiplicative] :
    Antitone (lowerCentralSeries H) :=
  antitone_nat_of_succ_le (lowerCentralSeries_succ_le H)

/-- `L^{i+1}` viewed as a Hom-Lie ideal of `L^i`. -/
def lowerCentralSeriesIdeal (H : HomLieAlgebra R L) [H.IsMultiplicative] (i : ℕ) :
    HomLieIdeal (lowerCentralSeries H i).toHomLieAlgebra :=
  (lowerCentralSeries H (i + 1)).toHomLieSubalgebra.toIdealOfLe
    (lowerCentralSeries_succ_le H i) fun _ hx _ _ ↦
      (lowerCentralSeries H (i + 1)).bracket_mem_left hx

/-- The derived series is always contained in the lower central series: `L^(i) ≤ L^i`. -/
theorem derivedSeries_le_lowerCentralSeries (H : HomLieAlgebra R L) [H.IsMultiplicative]
    (i : ℕ) : derivedSeries H i ≤ (lowerCentralSeries H i).toHomLieSubalgebra := by
  induction i with
  | zero => exact le_rfl
  | succ k ih =>
    rw [derivedSeries_succ, ← HomLieSubalgebra.toSubmodule_le_toSubmodule,
      HomLieSubalgebra.derived_toSubmodule, HomLieIdeal.toHomLieSubalgebra_toSubmodule,
      lowerCentralSeries_succ_toSubmodule]
    exact bracketSubmodule_mono H le_top ih

/-- A multiplicative Hom-Lie algebra `H` is *nilpotent of class at most `k`* if `L^k = {0}`. -/
def IsNilpotentOfClassLe (H : HomLieAlgebra R L) [H.IsMultiplicative] (k : ℕ) : Prop :=
  lowerCentralSeries H k = ⊥

/-- Unfolding lemma for `IsNilpotentOfClassLe`. -/
theorem isNilpotentOfClassLe_iff (H : HomLieAlgebra R L) [H.IsMultiplicative] (k : ℕ) :
    IsNilpotentOfClassLe H k ↔ lowerCentralSeries H k = ⊥ := Iff.rfl

/-- A multiplicative Hom-Lie algebra `H` is *nilpotent* if `L^n = {0}` for some `n : ℕ`. -/
def IsNilpotent (H : HomLieAlgebra R L) [H.IsMultiplicative] : Prop :=
  ∃ n : ℕ, lowerCentralSeries H n = ⊥

/-- Unfolding lemma for `IsNilpotent`. -/
theorem isNilpotent_iff (H : HomLieAlgebra R L) [H.IsMultiplicative] :
    IsNilpotent H ↔ ∃ n : ℕ, IsNilpotentOfClassLe H n := Iff.rfl

/-- A multiplicative Hom-Lie algebra `H` is *nilpotent of class `k`* if `L^k = {0}` and
(when `0 < k`) `L^{k-1} ≠ {0}`. -/
def IsNilpotentOfClass (H : HomLieAlgebra R L) [H.IsMultiplicative] (k : ℕ) : Prop :=
  lowerCentralSeries H k = ⊥ ∧ (0 < k → lowerCentralSeries H (k - 1) ≠ ⊥)

/-- Unfolding lemma for `IsNilpotentOfClass`. -/
theorem isNilpotentOfClass_iff (H : HomLieAlgebra R L) [H.IsMultiplicative] (k : ℕ) :
    IsNilpotentOfClass H k ↔
      lowerCentralSeries H k = ⊥ ∧ (0 < k → lowerCentralSeries H (k - 1) ≠ ⊥) :=
  Iff.rfl

/-- Nilpotent of class `k` implies nilpotent of class `≤ k`. -/
theorem IsNilpotentOfClass.isNilpotentOfClassLe {H : HomLieAlgebra R L} [H.IsMultiplicative]
    {k : ℕ} (hk : IsNilpotentOfClass H k) : IsNilpotentOfClassLe H k :=
  hk.1

/-- Nilpotent of class `k` implies nilpotent. -/
theorem IsNilpotentOfClass.isNilpotent {H : HomLieAlgebra R L} [H.IsMultiplicative]
    {k : ℕ} (hk : IsNilpotentOfClass H k) : IsNilpotent H :=
  ⟨k, hk.1⟩

/-- Nilpotent of class `≤ k` implies nilpotent. -/
theorem IsNilpotentOfClassLe.isNilpotent {H : HomLieAlgebra R L} [H.IsMultiplicative]
    {k : ℕ} (hk : IsNilpotentOfClassLe H k) : IsNilpotent H :=
  ⟨k, hk⟩

/-- Monotonicity of `IsNilpotentOfClassLe`: if `k ≤ m` and `L^k = ⊥`, then `L^m = ⊥`. -/
theorem IsNilpotentOfClassLe.mono {H : HomLieAlgebra R L} [H.IsMultiplicative]
    {k m : ℕ} (hk : IsNilpotentOfClassLe H k) (hkm : k ≤ m) :
    IsNilpotentOfClassLe H m :=
  le_bot_iff.mp ((lowerCentralSeries_antitone H hkm).trans hk.le)

/-- `H` is nilpotent of class `0` if and only if `L` is subsingleton. -/
theorem isNilpotentOfClass_zero_iff (H : HomLieAlgebra R L) [H.IsMultiplicative] :
    IsNilpotentOfClass H 0 ↔ Subsingleton L := by
  rw [isNilpotentOfClass_iff]
  simp only [lowerCentralSeries_zero, lt_self_iff_false, IsEmpty.forall_iff, and_true,
    ← HomLieIdeal.toSubmodule_inj, HomLieIdeal.top_toSubmodule,
    HomLieIdeal.bot_toSubmodule]
  constructor
  · intro h
    refine ⟨fun x y ↦ sub_eq_zero.mp ((Submodule.mem_bot R).mp ?_)⟩
    rw [← h]
    exact trivial
  · intro _
    ext x
    simp [Subsingleton.elim x 0]

/-- Nilpotency of class `≤ 1` is equivalent to being abelian. -/
theorem isNilpotentOfClassLe_one_iff_isAbelian (H : HomLieAlgebra R L) [H.IsMultiplicative] :
    IsNilpotentOfClassLe H 1 ↔ H.IsAbelian := by
  rw [isNilpotentOfClassLe_iff, ← HomLieIdeal.toSubmodule_inj,
    lowerCentralSeries_succ_toSubmodule, lowerCentralSeries_zero,
    HomLieIdeal.top_toSubmodule, HomLieIdeal.bot_toSubmodule, eq_bot_iff,
    bracketSubmodule_le_iff H, PaperLib.HomLieAlgebra.isAbelian_iff]
  simp

/-- For a nontrivial multiplicative Hom-Lie algebra, nilpotency of class `1` is equivalent to
being abelian. -/
theorem isNilpotentOfClass_one_iff_isAbelian (H : HomLieAlgebra R L) [H.IsMultiplicative]
    [Nontrivial L] : IsNilpotentOfClass H 1 ↔ H.IsAbelian := by
  rw [isNilpotentOfClass_iff, ← isNilpotentOfClassLe_iff, isNilpotentOfClassLe_one_iff_isAbelian]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hbot ↦ ?_⟩⟩
  rw [lowerCentralSeries_zero] at hbot
  have hsub : Subsingleton L :=
    (isNilpotentOfClass_zero_iff H).mp ⟨hbot, fun h0 ↦ absurd h0 (Nat.lt_irrefl 0)⟩
  obtain ⟨a, b, hab⟩ := ‹Nontrivial L›
  exact hab (Subsingleton.elim a b)

/-- Every nilpotent multiplicative Hom-Lie algebra has a unique minimal nilpotency class. -/
theorem IsNilpotent.exists_isNilpotentOfClass {H : HomLieAlgebra R L} [H.IsMultiplicative]
    (h : IsNilpotent H) : ∃ k : ℕ, IsNilpotentOfClass H k := by
  classical
  let k := Nat.find h
  have hk : lowerCentralSeries H k = ⊥ := Nat.find_spec h
  refine ⟨k, hk, fun hpos hprev ↦ ?_⟩
  have hlt : k - 1 < k := Nat.sub_lt hpos zero_lt_one
  exact Nat.find_min h hlt hprev

/-- Uniqueness of the exact nilpotency class. -/
theorem IsNilpotentOfClass.unique {H : HomLieAlgebra R L} [H.IsMultiplicative]
    {k m : ℕ} (hk : IsNilpotentOfClass H k) (hm : IsNilpotentOfClass H m) : k = m := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : k ≤ m - 1 := Nat.le_pred_of_lt hlt
    exact hm.2 (Nat.zero_lt_of_lt hlt) (hk.isNilpotentOfClassLe.mono hle)
  · have hle : m ≤ k - 1 := Nat.le_pred_of_lt hgt
    exact hk.2 (Nat.zero_lt_of_lt hgt) (hm.isNilpotentOfClassLe.mono hle)

end LowerCentralSeries

/-! ### 2. Central Series and Nilpotency implies Solvability -/

section CentralSeries

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

/-- An infinite descending central series `L = C 0 ⊇ C 1 ⊇ ⋯` satisfying `[L, C i] ≤ C (i+1)`. -/
def IsCentralSeries (H : HomLieAlgebra R L) (C : ℕ → HomLieSubalgebra H) : Prop :=
  C 0 = ⊤ ∧ Antitone C ∧
    ∀ i : ℕ, bracketSubmodule H ⊤ (C i).toSubmodule ≤ (C (i + 1)).toSubmodule

/-- **Minimality of the Lower Central Series (infinite)**: for any infinite central series `C`,
`L^i ≤ C i` for all `i : ℕ`. -/
theorem lowerCentralSeries_le_of_isCentralSeries {H : HomLieAlgebra R L} [H.IsMultiplicative]
    {C : ℕ → HomLieSubalgebra H} (hC : IsCentralSeries H C) (i : ℕ) :
    (lowerCentralSeries H i).toHomLieSubalgebra ≤ C i := by
  induction i with
  | zero =>
    rw [lowerCentralSeries_zero, hC.1]
    exact le_rfl
  | succ k ih =>
    rw [← HomLieSubalgebra.toSubmodule_le_toSubmodule,
      HomLieIdeal.toHomLieSubalgebra_toSubmodule, lowerCentralSeries_succ_toSubmodule]
    exact (bracketSubmodule_mono H le_rfl ih).trans (hC.2.2 k)

/-- The lower central series is an infinite central series. -/
theorem isCentralSeries_lowerCentralSeries (H : HomLieAlgebra R L) [H.IsMultiplicative] :
    IsCentralSeries H (fun i ↦ (lowerCentralSeries H i).toHomLieSubalgebra) :=
  ⟨rfl, fun _ _ h ↦ lowerCentralSeries_antitone H h, fun _ ↦ le_rfl⟩

namespace DescendingSeries

/-- A finite descending series `D` is a *central series* if `[L, D.step i] ≤ D.step (i + 1)`
for all `i < n`. -/
def IsCentral {H : HomLieAlgebra R L} {n : ℕ} (D : DescendingSeries H n) : Prop :=
  ∀ i : Fin n,
    bracketSubmodule H ⊤ (D.step i.castSucc).toSubmodule ≤ (D.step i.succ).toSubmodule

/-- A finite descending series has strict length `n` if (when `0 < n`) `D.step (n - 1) ≠ ⊥`. -/
def IsStrictLength {H : HomLieAlgebra R L} {n : ℕ} (D : DescendingSeries H n) : Prop :=
  0 < n → D.step ⟨n - 1, by omega⟩ ≠ ⊥

/-- Every finite central series is a solvable series. -/
theorem IsCentral.isSolvable {H : HomLieAlgebra R L} {n : ℕ} {D : DescendingSeries H n}
    (hD : D.IsCentral) : D.IsSolvable := by
  rw [isSolvable_iff_bracket_le]
  intro i
  exact (bracketSubmodule_mono H le_top le_rfl).trans (hD i)

end DescendingSeries

/-- **Minimality of the Lower Central Series (finite)**: if `D` is a finite central series, then
`L^i ≤ D.step i` for all `i ≤ n`. -/
theorem lowerCentralSeries_le_of_isCentral {H : HomLieAlgebra R L} [H.IsMultiplicative]
    {n : ℕ} (D : DescendingSeries H n) (hD : D.IsCentral) (i : Fin (n + 1)) :
    (lowerCentralSeries H i.val).toHomLieSubalgebra ≤ D.step i := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero =>
    change (lowerCentralSeries H 0).toHomLieSubalgebra ≤ D.step 0
    rw [lowerCentralSeries_zero, D.step_zero]
    exact le_rfl
  | succ j ih =>
    have hjlt : j < n := Nat.lt_of_succ_lt_succ hk
    have hstep := ih (Nat.lt_succ_of_lt hjlt)
    change (lowerCentralSeries H (j + 1)).toHomLieSubalgebra ≤ D.step ⟨j + 1, hk⟩
    rw [← HomLieSubalgebra.toSubmodule_le_toSubmodule,
      HomLieIdeal.toHomLieSubalgebra_toSubmodule, lowerCentralSeries_succ_toSubmodule]
    exact (bracketSubmodule_mono H le_rfl hstep).trans (hD ⟨j, hjlt⟩)

/-- The truncated lower central series as a `DescendingSeries k` whenever
`H.IsNilpotentOfClassLe k`. -/
def lowerCentralSeriesTrunc (H : HomLieAlgebra R L) [H.IsMultiplicative]
    {k : ℕ} (hk : IsNilpotentOfClassLe H k) : DescendingSeries H k where
  step i := (lowerCentralSeries H i.val).toHomLieSubalgebra
  step_zero := rfl
  step_last := by
    rw [Fin.val_last, hk]
    rfl
  antitone i := lowerCentralSeries_succ_le H i.val

/-- The truncated lower central series is always a central series. -/
theorem isCentral_lowerCentralSeriesTrunc (H : HomLieAlgebra R L) [H.IsMultiplicative]
    {k : ℕ} (hk : IsNilpotentOfClassLe H k) : (lowerCentralSeriesTrunc H hk).IsCentral :=
  fun _ ↦ le_rfl

/-- `H` is nilpotent of class `≤ k` if and only if `H` admits a central series of length `k`. -/
theorem isNilpotentOfClassLe_iff_exists_centralSeries (H : HomLieAlgebra R L) [H.IsMultiplicative]
    (k : ℕ) : IsNilpotentOfClassLe H k ↔ ∃ D : DescendingSeries H k, D.IsCentral := by
  constructor
  · intro hk
    exact ⟨lowerCentralSeriesTrunc H hk, isCentral_lowerCentralSeriesTrunc H hk⟩
  · rintro ⟨D, hD⟩
    have hle := lowerCentralSeries_le_of_isCentral D hD (Fin.last k)
    rw [Fin.val_last, D.step_last] at hle
    exact HomLieIdeal.toSubmodule_inj.mp (le_bot_iff.mp hle)

/-- Every nilpotent Hom-Lie algebra of class `≤ k` is solvable of class `≤ k`. -/
theorem IsNilpotentOfClassLe.isSolvableOfClassLe {H : HomLieAlgebra R L} [H.IsMultiplicative]
    {k : ℕ} (hk : IsNilpotentOfClassLe H k) : IsSolvableOfClassLe H k := by
  rw [isSolvableOfClassLe_iff]
  refine le_bot_iff.mp ((derivedSeries_le_lowerCentralSeries H k).trans ?_)
  rw [hk]
  exact le_rfl

/-- Every nilpotent Hom-Lie algebra is solvable. -/
theorem IsNilpotent.isSolvable {H : HomLieAlgebra R L} [H.IsMultiplicative]
    (h : IsNilpotent H) : IsSolvable H :=
  let ⟨k, (hk : IsNilpotentOfClassLe H k)⟩ := h
  ⟨k, hk.isSolvableOfClassLe⟩

end CentralSeries

/-! ### 3. Functoriality, Subalgebras, Quotients, and Products -/

section Closure

variable {R : Type u} [CommRing R]

/-- **Morphisms and lower central series**: `f (L₁^i) = (f(L₁))^i` inside `H₂`. -/
theorem lowerCentralSeries_map {L₁ : Type v} {L₂ : Type w}
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    {H₁ : HomLieAlgebra R L₁} {H₂ : HomLieAlgebra R L₂}
    [H₁.IsMultiplicative] [H₂.IsMultiplicative]
    (f : HomLieHom H₁ H₂) (i : ℕ) :
    (lowerCentralSeries H₁ i).toHomLieSubalgebra.map f =
      (lowerCentralSeries (_root_.HomLieHom.range f).toHomLieAlgebra i).toHomLieSubalgebra.map
        (_root_.HomLieHom.range f).incl := by
  induction i with
  | zero =>
    ext y
    simp only [lowerCentralSeries_zero, HomLieIdeal.mem_toHomLieSubalgebra,
      HomLieIdeal.mem_top, HomLieSubalgebra.mem_map, true_and, HomLieSubalgebra.incl_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨⟨f x, (_root_.HomLieHom.mem_range f).mpr ⟨x, rfl⟩⟩, hx⟩,
      fun ⟨⟨_, hx⟩, hy⟩ ↦ by
        obtain ⟨x, rfl⟩ := (_root_.HomLieHom.mem_range f).mp hx
        exact ⟨x, hy⟩⟩
  | succ k ih =>
    rw [← HomLieSubalgebra.toSubmodule_inj] at ih ⊢
    rw [HomLieSubalgebra.map_toSubmodule, HomLieIdeal.toHomLieSubalgebra_toSubmodule,
      lowerCentralSeries_succ_toSubmodule, map_bracketSubmodule f]
    rw [HomLieSubalgebra.map_toSubmodule, HomLieIdeal.toHomLieSubalgebra_toSubmodule,
      lowerCentralSeries_succ_toSubmodule, map_bracketSubmodule (_root_.HomLieHom.range f).incl]
    have htop : (⊤ : Submodule R L₁).map f.toLinearMap =
        (⊤ : Submodule R (_root_.HomLieHom.range f)).map
          (_root_.HomLieHom.range f).incl.toLinearMap := by
      ext y
      simp only [Submodule.mem_map, Submodule.mem_top, true_and, HomLieHom.coe_toLinearMap,
        HomLieSubalgebra.incl_apply, Subtype.exists, _root_.HomLieHom.mem_range]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨f x, ⟨x, rfl⟩, hx⟩, fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, hx⟩⟩
    rw [htop]
    have ih' : (lowerCentralSeries H₁ k).toSubmodule.map f.toLinearMap =
        (lowerCentralSeries (_root_.HomLieHom.range f).toHomLieAlgebra k).toSubmodule.map
          (_root_.HomLieHom.range f).incl.toLinearMap := by
      simpa [HomLieSubalgebra.map_toSubmodule] using ih
    rw [ih']

/-- For a surjective morphism `f : HomLieHom H₁ H₂`, `f (L₁^i) = L₂^i`. -/
theorem lowerCentralSeries_map_of_surjective {L₁ : Type v} {L₂ : Type w}
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    {H₁ : HomLieAlgebra R L₁} {H₂ : HomLieAlgebra R L₂}
    [H₁.IsMultiplicative] [H₂.IsMultiplicative]
    (f : HomLieHom H₁ H₂) (hf : Function.Surjective f) (i : ℕ) :
    (lowerCentralSeries H₁ i).toHomLieSubalgebra.map f =
      (lowerCentralSeries H₂ i).toHomLieSubalgebra := by
  induction i with
  | zero =>
    rw [← HomLieSubalgebra.toSubmodule_inj, HomLieSubalgebra.map_toSubmodule,
      lowerCentralSeries_zero, HomLieIdeal.toHomLieSubalgebra_toSubmodule,
      HomLieIdeal.top_toSubmodule]
    have hr := _root_.HomLieHom.range_eq_top_of_surjective f hf
    rw [← HomLieSubalgebra.toSubmodule_inj, _root_.HomLieHom.range_toSubmodule,
      HomLieSubalgebra.top_toSubmodule, LinearMap.range_eq_map] at hr
    exact hr
  | succ k ih =>
    rw [← HomLieSubalgebra.toSubmodule_inj] at ih ⊢
    rw [HomLieSubalgebra.map_toSubmodule, HomLieIdeal.toHomLieSubalgebra_toSubmodule,
      lowerCentralSeries_succ_toSubmodule, map_bracketSubmodule f,
      HomLieIdeal.toHomLieSubalgebra_toSubmodule, lowerCentralSeries_succ_toSubmodule]
    have htop : (⊤ : Submodule R L₁).map f.toLinearMap = ⊤ := by
      have hr := _root_.HomLieHom.range_eq_top_of_surjective f hf
      rw [← HomLieSubalgebra.toSubmodule_inj, _root_.HomLieHom.range_toSubmodule,
        HomLieSubalgebra.top_toSubmodule, LinearMap.range_eq_map] at hr
      exact hr
    have ih' : (lowerCentralSeries H₁ k).toSubmodule.map f.toLinearMap =
        (lowerCentralSeries H₂ k).toSubmodule := by
      simpa [HomLieSubalgebra.map_toSubmodule] using ih
    rw [htop, ih']

/-- Inclusion of a Hom-Lie subalgebra `S` preserves containment of lower central series:
`S^i ⊆ L^i`. -/
theorem lowerCentralSeries_subalgebra_le {L : Type v} [AddCommGroup L] [Module R L]
    {H : HomLieAlgebra R L} [H.IsMultiplicative] (S : HomLieSubalgebra H) (i : ℕ) :
    (lowerCentralSeries S.toHomLieAlgebra i).toHomLieSubalgebra.map S.incl ≤
      (lowerCentralSeries H i).toHomLieSubalgebra := by
  induction i with
  | zero => exact le_top
  | succ k ih =>
    rw [← HomLieSubalgebra.toSubmodule_le_toSubmodule, HomLieSubalgebra.map_toSubmodule,
      HomLieIdeal.toHomLieSubalgebra_toSubmodule, lowerCentralSeries_succ_toSubmodule,
      map_bracketSubmodule S.incl, HomLieIdeal.toHomLieSubalgebra_toSubmodule,
      lowerCentralSeries_succ_toSubmodule]
    refine bracketSubmodule_mono H le_top ?_
    rw [← HomLieSubalgebra.toSubmodule_le_toSubmodule, HomLieSubalgebra.map_toSubmodule,
      HomLieIdeal.toHomLieSubalgebra_toSubmodule] at ih
    exact ih

/-- If `H₁` is nilpotent of class `≤ k` and `f : HomLieHom H₁ H₂`, then `f.range` is nilpotent
of class `≤ k`. -/
theorem IsNilpotentOfClassLe.range {L₁ : Type v} {L₂ : Type w}
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    {H₁ : HomLieAlgebra R L₁} {H₂ : HomLieAlgebra R L₂}
    [H₁.IsMultiplicative] [H₂.IsMultiplicative]
    {k : ℕ} (hk : IsNilpotentOfClassLe H₁ k) (f : HomLieHom H₁ H₂) :
    IsNilpotentOfClassLe (_root_.HomLieHom.range f).toHomLieAlgebra k := by
  rw [isNilpotentOfClassLe_iff] at hk ⊢
  have himg :
      (lowerCentralSeries (_root_.HomLieHom.range f).toHomLieAlgebra k).toHomLieSubalgebra.map
        (_root_.HomLieHom.range f).incl = ⊥ := by
    rw [← lowerCentralSeries_map f k, hk]
    ext y
    simp [eq_comm]
  ext ⟨x, hx⟩
  simp only [HomLieIdeal.mem_bot]
  constructor
  · intro hxmem
    have hmem : x ∈
        (lowerCentralSeries
            (_root_.HomLieHom.range f).toHomLieAlgebra k).toHomLieSubalgebra.map
          (_root_.HomLieHom.range f).incl :=
      (HomLieSubalgebra.mem_map (_root_.HomLieHom.range f).incl _).mpr ⟨⟨x, hx⟩, hxmem, rfl⟩
    rw [himg, HomLieSubalgebra.mem_bot] at hmem
    exact Subtype.ext hmem
  · intro h0
    rw [h0]
    exact zero_mem _

/-- Every Hom-Lie subalgebra of a nilpotent Hom-Lie algebra of class `≤ k` is nilpotent of
class `≤ k`. -/
theorem IsNilpotentOfClassLe.subalgebra {L : Type v} [AddCommGroup L] [Module R L]
    {H : HomLieAlgebra R L} [H.IsMultiplicative]
    {k : ℕ} (hk : IsNilpotentOfClassLe H k) (S : HomLieSubalgebra H) :
    IsNilpotentOfClassLe S.toHomLieAlgebra k := by
  rw [isNilpotentOfClassLe_iff] at hk ⊢
  have hle : (lowerCentralSeries S.toHomLieAlgebra k).toHomLieSubalgebra.map S.incl ≤ ⊥ := by
    refine (lowerCentralSeries_subalgebra_le S k).trans ?_
    rw [hk]
    exact le_rfl
  ext ⟨x, hx⟩
  simp only [HomLieIdeal.mem_bot]
  constructor
  · intro hxmem
    have hmem : (S.incl ⟨x, hx⟩ : L) ∈ (⊥ : HomLieSubalgebra H) :=
      hle ((HomLieSubalgebra.mem_map S.incl _).mpr ⟨⟨x, hx⟩, hxmem, rfl⟩)
    exact Subtype.ext ((HomLieSubalgebra.mem_bot).mp hmem)
  · intro h0
    rw [h0]
    exact zero_mem _

/-- Every Hom-Lie subalgebra of a nilpotent Hom-Lie algebra is nilpotent. -/
theorem IsNilpotent.subalgebra {L : Type v} [AddCommGroup L] [Module R L]
    {H : HomLieAlgebra R L} [H.IsMultiplicative] (h : IsNilpotent H) (S : HomLieSubalgebra H) :
    IsNilpotent S.toHomLieAlgebra :=
  let ⟨k, (hk : IsNilpotentOfClassLe H k)⟩ := h
  ⟨k, hk.subalgebra S⟩

/-- Every quotient of a nilpotent Hom-Lie algebra of class `≤ k` is nilpotent of class `≤ k`. -/
theorem IsNilpotentOfClassLe.quotient {L : Type v} [AddCommGroup L] [Module R L]
    {H : HomLieAlgebra R L} [H.IsMultiplicative]
    {k : ℕ} (hk : IsNilpotentOfClassLe H k) (I : HomLieIdeal H) :
    IsNilpotentOfClassLe (HomLieIdeal.Quotient.homLieAlgebra I) k := by
  rw [isNilpotentOfClassLe_iff] at hk ⊢
  rw [← HomLieIdeal.toSubmodule_inj]
  have hmap :
      (lowerCentralSeries (HomLieIdeal.Quotient.homLieAlgebra I) k).toHomLieSubalgebra =
        (⊥ : HomLieSubalgebra (HomLieIdeal.Quotient.homLieAlgebra I)) := by
    rw [← lowerCentralSeries_map_of_surjective I.mkQ I.mkQ_surjective k, hk]
    ext q
    simp [eq_comm]
  exact congrArg HomLieSubalgebra.toSubmodule hmap

/-- Every quotient of a nilpotent Hom-Lie algebra is nilpotent. -/
theorem IsNilpotent.quotient {L : Type v} [AddCommGroup L] [Module R L]
    {H : HomLieAlgebra R L} [H.IsMultiplicative] (h : IsNilpotent H) (I : HomLieIdeal H) :
    IsNilpotent (HomLieIdeal.Quotient.homLieAlgebra I) :=
  let ⟨k, (hk : IsNilpotentOfClassLe H k)⟩ := h
  ⟨k, hk.quotient I⟩

/-- Lower central series of a direct product `(L₁ × L₂)^i = L₁^i × L₂^i`. -/
theorem lowerCentralSeries_prod {L₁ : Type v} {L₂ : Type w}
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    (H₁ : HomLieAlgebra R L₁) (H₂ : HomLieAlgebra R L₂)
    [H₁.IsMultiplicative] [H₂.IsMultiplicative] (i : ℕ) :
    (lowerCentralSeries (H₁.prod H₂) i).toSubmodule =
      (lowerCentralSeries H₁ i).toSubmodule.prod (lowerCentralSeries H₂ i).toSubmodule := by
  induction i with
  | zero =>
    ext ⟨x, y⟩
    simp
  | succ k ih =>
    rw [lowerCentralSeries_succ_toSubmodule, ih]
    have htop : (⊤ : Submodule R (L₁ × L₂)) = (⊤ : Submodule R L₁).prod (⊤ : Submodule R L₂) := by
      ext ⟨x, y⟩
      simp
    rw [htop, HomLieAlgebra.bracketSubmodule_prod]
    rfl

/-- Product of nilpotent Hom-Lie algebras of classes `≤ k` and `≤ m` is nilpotent of class
`≤ max k m`. -/
theorem isNilpotentOfClassLe_prod_max {L₁ : Type v} {L₂ : Type w}
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    {H₁ : HomLieAlgebra R L₁} {H₂ : HomLieAlgebra R L₂}
    [H₁.IsMultiplicative] [H₂.IsMultiplicative] {k m : ℕ}
    (hk : IsNilpotentOfClassLe H₁ k) (hm : IsNilpotentOfClassLe H₂ m) :
    IsNilpotentOfClassLe (H₁.prod H₂) (max k m) := by
  rw [isNilpotentOfClassLe_iff, ← HomLieIdeal.toSubmodule_inj, lowerCentralSeries_prod,
    HomLieIdeal.bot_toSubmodule]
  have h1 : (lowerCentralSeries H₁ (max k m)).toSubmodule = ⊥ := by
    rw [← HomLieIdeal.bot_toSubmodule, HomLieIdeal.toSubmodule_inj]
    exact hk.mono (le_max_left k m)
  have h2 : (lowerCentralSeries H₂ (max k m)).toSubmodule = ⊥ := by
    rw [← HomLieIdeal.bot_toSubmodule, HomLieIdeal.toSubmodule_inj]
    exact hm.mono (le_max_right k m)
  rw [h1, h2]
  ext ⟨x, y⟩
  simp

/-- **Exact nilpotency class of a direct product**: if `H₁` is nilpotent of class `k` and `H₂` is
nilpotent of class `m`, then `H₁.prod H₂` is nilpotent of class `max k m`. -/
theorem isNilpotentOfClass_prod {L₁ : Type v} {L₂ : Type w}
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    {H₁ : HomLieAlgebra R L₁} {H₂ : HomLieAlgebra R L₂}
    [H₁.IsMultiplicative] [H₂.IsMultiplicative] {k m : ℕ}
    (hk : IsNilpotentOfClass H₁ k) (hm : IsNilpotentOfClass H₂ m) :
    IsNilpotentOfClass (H₁.prod H₂) (max k m) := by
  refine ⟨isNilpotentOfClassLe_prod_max hk.1 hm.1, fun hpos hbot ↦ ?_⟩
  rw [← HomLieIdeal.toSubmodule_inj, lowerCentralSeries_prod, HomLieIdeal.bot_toSubmodule] at hbot
  rcases le_total k m with hkm | hmk
  · have hmpos : 0 < m := lt_of_lt_of_le hpos (max_le (hkm.trans le_rfl) le_rfl)
    rw [max_eq_right hkm] at hbot
    apply hm.2 hmpos
    rw [← HomLieIdeal.toSubmodule_inj, HomLieIdeal.bot_toSubmodule]
    ext y
    constructor
    · intro hy
      have hmem : ((0 : L₁), y) ∈
          (lowerCentralSeries H₁ (m - 1)).toSubmodule.prod
            (lowerCentralSeries H₂ (m - 1)).toSubmodule := ⟨zero_mem _, hy⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact (Prod.ext_iff.mp hmem).2
    · intro hy
      rw [(Submodule.mem_bot R).mp hy]
      exact zero_mem _
  · have hkpos : 0 < k := lt_of_lt_of_le hpos (max_le le_rfl hmk)
    rw [max_eq_left hmk] at hbot
    apply hk.2 hkpos
    rw [← HomLieIdeal.toSubmodule_inj, HomLieIdeal.bot_toSubmodule]
    ext x
    constructor
    · intro hx
      have hmem : (x, (0 : L₂)) ∈
          (lowerCentralSeries H₁ (k - 1)).toSubmodule.prod
            (lowerCentralSeries H₂ (k - 1)).toSubmodule := ⟨hx, zero_mem _⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact (Prod.ext_iff.mp hmem).1
    · intro hx
      rw [(Submodule.mem_bot R).mp hx]
      exact zero_mem _

/-- Direct product of two nilpotent Hom-Lie algebras is nilpotent. -/
theorem isNilpotent_prod {L₁ : Type v} {L₂ : Type w}
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    {H₁ : HomLieAlgebra R L₁} {H₂ : HomLieAlgebra R L₂}
    [H₁.IsMultiplicative] [H₂.IsMultiplicative]
    (h₁ : IsNilpotent H₁) (h₂ : IsNilpotent H₂) : IsNilpotent (H₁.prod H₂) :=
  let ⟨k, hk⟩ := h₁
  let ⟨m, hm⟩ := h₂
  ⟨max k m, isNilpotentOfClassLe_prod_max hk hm⟩

end Closure

end HomLieAlgebra

namespace HomLieEquiv

variable {R : Type u} [CommRing R]
variable {L₁ : Type v} [AddCommGroup L₁] [Module R L₁]
variable {L₂ : Type w} [AddCommGroup L₂] [Module R L₂]
variable {H₁ : HomLieAlgebra R L₁} {H₂ : HomLieAlgebra R L₂}

/-- Forward image of the lower central series under a `HomLieEquiv`. -/
theorem lowerCentralSeries_map [H₁.IsMultiplicative] [H₂.IsMultiplicative]
    (e : HomLieEquiv H₁ H₂) (i : ℕ) :
    (_root_.HomLieAlgebra.lowerCentralSeries H₁ i).toHomLieSubalgebra.map e.toHomLieHom =
      (_root_.HomLieAlgebra.lowerCentralSeries H₂ i).toHomLieSubalgebra :=
  _root_.HomLieAlgebra.lowerCentralSeries_map_of_surjective
    e.toHomLieHom e.toLinearEquiv.surjective i

/-- `IsNilpotentOfClassLe` transfers along a `HomLieEquiv`. -/
theorem isNilpotentOfClassLe_iff [H₁.IsMultiplicative] [H₂.IsMultiplicative]
    (e : HomLieEquiv H₁ H₂) (k : ℕ) :
    _root_.HomLieAlgebra.IsNilpotentOfClassLe H₁ k ↔
      _root_.HomLieAlgebra.IsNilpotentOfClassLe H₂ k := by
  constructor
  · intro hk
    rw [_root_.HomLieAlgebra.isNilpotentOfClassLe_iff] at hk ⊢
    rw [← HomLieIdeal.toSubmodule_inj]
    have hmap : (_root_.HomLieAlgebra.lowerCentralSeries H₂ k).toHomLieSubalgebra =
        (⊥ : HomLieSubalgebra H₂) := by
      rw [← lowerCentralSeries_map e k, hk]
      ext y
      simp [eq_comm]
    exact congrArg HomLieSubalgebra.toSubmodule hmap
  · intro hk
    rw [_root_.HomLieAlgebra.isNilpotentOfClassLe_iff] at hk ⊢
    rw [← HomLieIdeal.toSubmodule_inj]
    have hmap : (_root_.HomLieAlgebra.lowerCentralSeries H₁ k).toHomLieSubalgebra =
        (⊥ : HomLieSubalgebra H₁) := by
      rw [← lowerCentralSeries_map e.symm k, hk]
      ext x
      simp [eq_comm]
    exact congrArg HomLieSubalgebra.toSubmodule hmap

/-- `IsNilpotentOfClass` transfers along a `HomLieEquiv`. -/
theorem isNilpotentOfClass_iff [H₁.IsMultiplicative] [H₂.IsMultiplicative]
    (e : HomLieEquiv H₁ H₂) (k : ℕ) :
    _root_.HomLieAlgebra.IsNilpotentOfClass H₁ k ↔
      _root_.HomLieAlgebra.IsNilpotentOfClass H₂ k := by
  simp only [_root_.HomLieAlgebra.isNilpotentOfClass_iff, ne_eq,
    ← _root_.HomLieAlgebra.isNilpotentOfClassLe_iff]
  rw [isNilpotentOfClassLe_iff e k, isNilpotentOfClassLe_iff e (k - 1)]

/-- `IsNilpotent` transfers along a `HomLieEquiv`. -/
theorem isNilpotent_iff [H₁.IsMultiplicative] [H₂.IsMultiplicative]
    (e : HomLieEquiv H₁ H₂) :
    _root_.HomLieAlgebra.IsNilpotent H₁ ↔ _root_.HomLieAlgebra.IsNilpotent H₂ := by
  simp only [_root_.HomLieAlgebra.isNilpotent_iff, isNilpotentOfClassLe_iff e]

end HomLieEquiv
