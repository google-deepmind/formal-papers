module

public import PaperLib.Algebra.SkewBrace.Simple

/-!
# Soluble Skew Left Braces and Minimal Ideals

This module develops the derived series, soluble (solvable) skew left braces, their ideal-chain
characterization, closure properties, and minimal ideals:

1. **Derived series**: the $0$-indexed derived series $\partial_n(A)$
   (`SkewLeftBrace.derivedSeries`) of iterated ideal commutators $\partial_0(A) = \top$ and
   $\partial_{n+1}(A) = [\partial_n(A), \partial_n(A)]^A$, antitonicity, comparison with the
   descending central series $\Gamma_{n+1}(A)$ (`SkewLeftBrace.lowerCentralSeries`), surjective
   functoriality, and subbrace inclusion.
2. **Soluble skew left braces and ideal-chain characterization**: soluble skew left braces
   (`SkewLeftBrace.IsSolvable`), characterization of abelian factor quotients $K / J$ via
   $[K, K]^A \le J$, and equivalence between solubility and the existence of a finite ascending
   ideal chain $\bot = I_0 \le I_1 \le \cdots \le I_n = \top$ with abelian factor skew left braces
   $I_{k+1} / I_k$.
3. **Closure properties and underlying group solubility**: implication from central nilpotency and
   abelianness to solubility, closure of `SkewLeftBrace.IsSolvable` under subbraces, ideals,
   surjective homomorphisms, quotients, isomorphisms, extensions by abelian ideals, and binary
   direct products, and solubility of both the additive group $(A, +)$ and the multiplicative group
   $(A, \cdot)$.
4. **Minimal ideals and simple soluble skew left braces**: abelianness of every minimal ideal $M$ of
   a soluble skew left brace, elementary abelian prime-power structure $|M| = q^n$ ($q$ prime,
   $n \ge 1$, $q x = 0$, $x^q = 1$) when $A$ is also finite, and abelianness of prime order for
   every finite simple soluble skew left brace, together with a nontrivial finite soluble skew left
   brace on $\mathrm{Sym}(3)$ that is not centrally nilpotent.

## Main declarations

- `SkewLeftBrace.derivedSeries`, `SkewLeftBrace.derivedSeries_def`,
  `SkewLeftBrace.derivedSeries_zero`, `SkewLeftBrace.derivedSeries_succ`,
  `SkewLeftBrace.derivedSeries_one`, `SkewLeftBrace.derivedSeries_antitone`,
  `SkewLeftBrace.derivedSeries_le_lowerCentralSeries`, `SkewLeftBrace.map_derivedSeries`,
  `SkewLeftBrace.map_subtype_derivedSeries_le`: derived series of ideals and functoriality.
- `SkewLeftBrace.IsSolvable`, `SkewLeftBrace.isSolvable_iff`,
  `SkewLeftBrace.isAbelian_factorQuotient_iff_idealCommutator_le`,
  `SkewLeftBrace.idealCommutator_self_eq_bot_of_isAbelian`,
  `SkewLeftBrace.isAbelian_quotient_iff_idealCommutator_top_le`,
  `SkewLeftBrace.isSolvable_iff_exists_idealChain`: soluble skew left braces, abelian factor
  criterion, and ascending abelian-factor ideal-chain characterization.
- `SkewLeftBrace.IsCentrallyNilpotent.toIsSolvable`, `SkewLeftBrace.IsAbelian.isSolvable`,
  `SkewLeftBrace.instIsSolvableSubtype`, `SkewLeftBrace.instIsSolvableIdealSubtype`,
  `SkewLeftBrace.IsSolvable.of_surjective`, `SkewLeftBrace.instIsSolvableQuotient`,
  `SkewLeftBrace.isSolvable_congr`, `SkewLeftBrace.IsSolvable.of_isAbelian_ideal_of_quotient`,
  `SkewLeftBrace.instIsSolvableProd`, `SkewLeftBrace.IsSolvable.isSolvable_addGroup`,
  `SkewLeftBrace.IsSolvable.isSolvable_mulGroup`: closure properties and group solubility.
- `SkewLeftBrace.Ideal.IsMinimal.isAbelian_of_isSolvable`,
  `SkewLeftBrace.Ideal.IsMinimal.exists_prime_pow_of_isSolvable`,
  `SkewLeftBrace.isAbelian_and_prime_natCard_of_isSimple_of_isSolvable`,
  `SkewLeftBrace.IsSimple.isAbelian_of_isSolvable`,
  `SkewLeftBrace.IsSimple.prime_natCard_of_isSolvable`,
  `SkewLeftBrace.exists_nontrivial_isSolvable_not_isCentrallyNilpotent`: minimal ideals of soluble
  skew braces, finite simple soluble skew braces, and nontrivial separation witness.

## References

* Marco Damele, Vicent Pérez Calabuig, *On a Cauchy theorem for finite skew braces*,
  arXiv:2602.22080 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped commutatorElement

namespace SkewLeftBrace

open PaperLib
open PaperLib.SkewLeftBrace

/-! ### 1. Derived Series of Ideals -/

section DerivedSeries

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

variable (A) in
/-- The **derived series** $\partial_n(A)$ (`SkewLeftBrace.derivedSeries A n : Ideal A`) of a skew
left brace $A$, defined recursively by $\partial_0(A) = \top$ and
$\partial_{n+1}(A) = [\partial_n(A), \partial_n(A)]^A$. -/
def derivedSeries : ℕ → Ideal A
  | 0 => ⊤
  | n + 1 => idealCommutator (derivedSeries n) (derivedSeries n)

variable (A) in
/-- Definitional expansion of `SkewLeftBrace.derivedSeries`. -/
theorem derivedSeries_def (n : ℕ) :
    derivedSeries A n = Nat.rec ⊤ (fun _ I ↦ idealCommutator I I) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun I : Ideal A ↦ idealCommutator I I) ih

/-- The $0$-th term of `SkewLeftBrace.derivedSeries` is `⊤`. -/
@[simp, grind =]
theorem derivedSeries_zero : derivedSeries A 0 = ⊤ := rfl

/-- The $(n + 1)$-th term of `SkewLeftBrace.derivedSeries` is the ideal commutator of the $n$-th
term with itself. -/
@[simp, grind =]
theorem derivedSeries_succ (n : ℕ) :
    derivedSeries A (n + 1) = idealCommutator (derivedSeries A n) (derivedSeries A n) := rfl

/-- The first derived ideal $\partial_1(A)$ equals $[\top, \top]^A$. -/
theorem derivedSeries_one : derivedSeries A 1 = idealCommutator ⊤ ⊤ := rfl

/-- Antitonicity of `SkewLeftBrace.derivedSeries`:
$m \le n \implies \partial_n(A) \le \partial_m(A)$. -/
theorem derivedSeries_antitone : Antitone (derivedSeries A) :=
  antitone_nat_of_succ_le fun n ↦ idealCommutator_le_left (derivedSeries A n) (derivedSeries A n)

/-- Every term of the derived series is contained in the corresponding term of the descending
central series: $\partial_n(A) \le \Gamma_{n+1}(A)$ (`lowerCentralSeries A n`). -/
theorem derivedSeries_le_lowerCentralSeries (n : ℕ) :
    derivedSeries A n ≤ lowerCentralSeries A n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [derivedSeries_succ, lowerCentralSeries_succ]
    exact idealCommutator_mono ih le_top

/-- Surjective skew left brace homomorphisms preserve the derived series:
$f(\partial_n(A)) = \partial_n(B)$. -/
theorem map_derivedSeries {f : SkewLeftBraceHom A B} (hf : Function.Surjective f) (n : ℕ) :
    (derivedSeries A n).map hf = derivedSeries B n := by
  induction n with
  | zero =>
    rw [derivedSeries_zero, derivedSeries_zero, eq_top_iff]
    intro b _
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨a, Ideal.mem_top a, rfl⟩
  | succ n ih =>
    rw [derivedSeries_succ, derivedSeries_succ, map_idealCommutator hf, ih]

private lemma map_idealCommutator_le_idealCommutator_comap (f : SkewLeftBraceHom A B)
    (I J : Ideal A) (K L : Ideal B) (hI : I ≤ K.comap f) (hJ : J ≤ L.comap f) :
    (idealCommutator I J).toSubbrace.map f ≤ (idealCommutator K L).toSubbrace := by
  rintro _ ⟨a, ha, rfl⟩
  have hle : idealCommutator I J ≤ (idealCommutator K L).comap f := by
    rw [idealCommutator_le_iff, starSubgroup_le_iff, starSubgroup_le_iff, addCommSubgroup_le_iff]
    refine ⟨fun x hx y hy ↦ ?_, fun y hy x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
    · change f (star x y) ∈ idealCommutator K L
      rw [f.map_star]
      exact star_mem_idealCommutator_left (hI hx) (hJ hy)
    · change f (star y x) ∈ idealCommutator K L
      rw [f.map_star]
      exact star_mem_idealCommutator_right (hI hx) (hJ hy)
    · change f (x + y - x - y) ∈ idealCommutator K L
      rw [f.map_sub, f.map_sub, f.map_add]
      exact addComm_mem_idealCommutator (hI hx) (hJ hy)
  exact hle ha

/-- Every skew left brace homomorphism maps the derived series of its domain into the derived series
of its codomain. -/
theorem map_derivedSeries_le (f : SkewLeftBraceHom A B) (n : ℕ) :
    (derivedSeries A n).toSubbrace.map f ≤ (derivedSeries B n).toSubbrace := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    have hcomap : derivedSeries A n ≤ (derivedSeries B n).comap f := fun x hx ↦ ih ⟨x, hx, rfl⟩
    rw [derivedSeries_succ, derivedSeries_succ]
    exact map_idealCommutator_le_idealCommutator_comap f _ _ _ _ hcomap hcomap

/-- Subbrace inclusion for the derived series: for any subbrace $S$ of $A$ and $n \in \mathbb{N}$,
the image of $\partial_n(S)$ in $A$ is contained in $\partial_n(A)$. -/
theorem map_subtype_derivedSeries_le (S : Subbrace A) (n : ℕ) :
    (derivedSeries S n).toSubbrace.map S.subtype ≤ (derivedSeries A n).toSubbrace :=
  map_derivedSeries_le S.subtype n

end DerivedSeries

/-! ### 2. Soluble Skew Left Braces and Ideal-Chain Characterization -/

section SolvableAndIdealChain

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

variable (A) in
/-- A skew left brace $A$ is **soluble** (or **solvable**, `SkewLeftBrace.IsSolvable A`) if some
term $\partial_n(A)$ (`derivedSeries A n`) of its derived series vanishes. -/
class IsSolvable : Prop where
  /-- Vanishing of some term of the derived series. -/
  exists_derivedSeries_eq_bot : ∃ n : ℕ, derivedSeries A n = ⊥

variable (A) in
/-- Logical characterization of `SkewLeftBrace.IsSolvable`. -/
@[simp, grind =]
theorem isSolvable_iff : IsSolvable A ↔ ∃ n : ℕ, derivedSeries A n = ⊥ :=
  ⟨fun h ↦ h.exists_derivedSeries_eq_bot, fun h ↦ ⟨h⟩⟩

private lemma isAbelian_of_surjective (hA : IsAbelian A) (f : SkewLeftBraceHom A B)
    (hf : Function.Surjective f) : IsAbelian B := by
  rw [isAbelian_iff_socle_eq_top, eq_top_iff] at hA ⊢
  intro y _
  obtain ⟨x, rfl⟩ := hf y
  have hx := mem_socle_iff.mp (hA (Ideal.mem_top x))
  refine mem_socle_iff.mpr ⟨fun b ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := hf b
    rw [← f.map_lambdaFun, hx.1]
  · obtain ⟨a, rfl⟩ := hf b
    rw [← f.map_add, ← f.map_add, hx.2]

/-- Skew left brace isomorphisms preserve `SkewLeftBrace.IsAbelian`. -/
theorem isAbelian_congr (e : SkewLeftBraceEquiv A B) : IsAbelian A ↔ IsAbelian B :=
  ⟨fun h ↦ isAbelian_of_surjective h e.toSkewLeftBraceHom e.surjective,
   fun h ↦ isAbelian_of_surjective h e.symm.toSkewLeftBraceHom e.symm.surjective⟩

/-- **Abelian factor criterion**: for ideals $J \le K$ of $A$, the factor skew left brace $K / J$
(`Ideal.FactorQuotient K J`) is abelian if and only if $[K, K]^A \le J$. -/
theorem isAbelian_factorQuotient_iff_idealCommutator_le {J K : Ideal A} (hJK : J ≤ K) :
    IsAbelian (Ideal.FactorQuotient K J) ↔ idealCommutator K K ≤ J := by
  have hKJ : K ⊓ J = J := inf_of_le_right hJK
  let q := Ideal.Quotient.mk (J.comap K.subtype)
  have hq_surj : Function.Surjective q := Ideal.Quotient.mk_surjective (J.comap K.subtype)
  conv_rhs => rw [← hKJ, le_inf_iff, and_iff_right (idealCommutator_le_left K K)]
  rw [isAbelian_iff_socle_eq_top, eq_top_iff, idealCommutator_le_iff, starSubgroup_le_iff,
    addCommSubgroup_le_iff]
  constructor
  · intro h
    have hrel : ∀ (x y : K), star x.val y.val ∈ J ∧ x.val + y.val - x.val - y.val ∈ J :=
        fun x y ↦ by
      have hsoc := mem_socle_iff_star_eq_zero.mp (h (Ideal.mem_top (q x)))
      have hs : q (star x y) = 0 := by rw [q.map_star]; exact hsoc.1 (q y)
      have hc : q (x + y - x - y) = 0 := by
        rw [q.map_sub, q.map_sub, q.map_add]; exact hsoc.2 (q y)
      exact ⟨(Ideal.Quotient.mk_eq_zero_iff (J.comap K.subtype)).mp hs,
        (Ideal.Quotient.mk_eq_zero_iff (J.comap K.subtype)).mp hc⟩
    exact ⟨fun x hx y hy ↦ (hrel ⟨x, hx⟩ ⟨y, hy⟩).1,
      fun y hy x hx ↦ (hrel ⟨y, hy⟩ ⟨x, hx⟩).1,
      fun x hx y hy ↦ (hrel ⟨x, hx⟩ ⟨y, hy⟩).2⟩
  · rintro ⟨hstar, _, hcomm⟩ z _
    obtain ⟨x, rfl⟩ := hq_surj z
    rw [mem_socle_iff_star_eq_zero]
    refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := hq_surj w
      rw [← q.map_star, Ideal.Quotient.mk_eq_zero_iff]
      exact hstar x.val x.property y.val y.property
    · obtain ⟨y, rfl⟩ := hq_surj w
      rw [← q.map_add, ← q.map_sub, ← q.map_sub, Ideal.Quotient.mk_eq_zero_iff]
      exact hcomm x.val x.property y.val y.property

private def subbraceEquivTop : SkewLeftBraceEquiv (⊤ : Ideal A) A where
  toFun x := x.val
  invFun a := ⟨a, Ideal.mem_top a⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private noncomputable def factorQuotientBotEquiv (I : Ideal A) :
    SkewLeftBraceEquiv (Ideal.FactorQuotient I ⊥) I :=
  Ideal.quotientEquivOfKerSurj ((⊥ : Ideal A).comap I.subtype) (SkewLeftBraceHom.id I)
    (fun x ↦ by
      rw [SkewLeftBraceHom.id_apply, Ideal.mem_comap, Ideal.subtype_apply, Ideal.mem_bot]
      exact Subtype.ext_iff)
    Function.surjective_id

/-- If an ideal $I$ of $A$ is abelian as a skew left brace, then $[I, I]^A = \bot$. -/
theorem idealCommutator_self_eq_bot_of_isAbelian {I : Ideal A} (hI : IsAbelian I) :
    idealCommutator I I = ⊥ := by
  rw [← le_bot_iff, ← isAbelian_factorQuotient_iff_idealCommutator_le bot_le]
  exact (isAbelian_congr (factorQuotientBotEquiv I)).mpr hI

/-- Universal property of $[\top, \top]^A$: for any ideal $I$ of $A$, the quotient skew left brace
$A / I$ is abelian if and only if $[\top, \top]^A \le I$. -/
theorem isAbelian_quotient_iff_idealCommutator_top_le {I : Ideal A} :
    IsAbelian (A ⧸ I.toAddSubgroup) ↔ idealCommutator (⊤ : Ideal A) ⊤ ≤ I := by
  have heqv : SkewLeftBraceEquiv (Ideal.FactorQuotient (⊤ : Ideal A) I) (A ⧸ I.toAddSubgroup) :=
    Ideal.quotientEquivOfKerSurj (I.comap (⊤ : Ideal A).subtype)
      ((Ideal.Quotient.mk I).comp (⊤ : Ideal A).subtype)
      (fun x ↦ Ideal.Quotient.mk_eq_zero_iff I)
      (fun q ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective I q
        exact ⟨⟨a, Ideal.mem_top a⟩, rfl⟩)
  rw [← isAbelian_congr heqv, isAbelian_factorQuotient_iff_idealCommutator_le le_top]

/-- **Ideal-chain characterization of soluble skew left braces**: a skew left brace $A$ is soluble
if and only if there exists a finite ascending chain of ideals
$\bot = I_0 \le I_1 \le \cdots \le I_n = \top$ of $A$ whose factor skew left braces
$I_{k+1} / I_k$ are abelian for all $0 \le k < n$. -/
theorem isSolvable_iff_exists_idealChain :
    IsSolvable A ↔
      ∃ (n : ℕ) (I : Fin (n + 1) → Ideal A),
        I 0 = ⊥ ∧ I (Fin.last n) = ⊤ ∧ Monotone I ∧
          ∀ k : Fin n, IsAbelian (Ideal.FactorQuotient (I k.succ) (I k.castSucc)) := by
  rw [isSolvable_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, fun j ↦ derivedSeries A (n - j.val), ?_, ?_, ?_, ?_⟩
    · simp [hn]
    · simp
    · intro i j hij
      exact derivedSeries_antitone (Nat.sub_le_sub_left hij n)
    · intro k
      have hk_le : derivedSeries A (n - k.castSucc.val) ≤ derivedSeries A (n - k.succ.val) :=
        derivedSeries_antitone (Nat.sub_le_sub_left (Nat.le_succ k.val) n)
      rw [isAbelian_factorQuotient_iff_idealCommutator_le hk_le]
      have hidx : n - k.castSucc.val = n - (k.val + 1) + 1 := by
        rw [Fin.val_castSucc]
        omega
      rw [hidx, derivedSeries_succ]
      rfl
  · rintro ⟨n, I, h0, hlast, hmono, hab⟩
    refine ⟨n, le_bot_iff.mp ?_⟩
    suffices h : ∀ j : ℕ, (hj : j ≤ n) → derivedSeries A j ≤ I ⟨n - j, by omega⟩ by
      simpa [h0] using h n le_rfl
    intro j
    induction j with
    | zero =>
      intro _
      have hlast_eq : (⟨n - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (Nat.sub_zero n)
      rw [derivedSeries_zero, hlast_eq, hlast]
    | succ j ih =>
      intro hj
      have hj_lt : n - (j + 1) < n := by omega
      let k : Fin n := ⟨n - (j + 1), hj_lt⟩
      have hk_succ : k.succ = ⟨n - j, by omega⟩ :=
        Fin.ext (by change n - (j + 1) + 1 = n - j; omega)
      have hk_cast : k.castSucc = ⟨n - (j + 1), by omega⟩ := Fin.ext rfl
      have hcomm_le : idealCommutator (I k.succ) (I k.succ) ≤ I k.castSucc :=
        (isAbelian_factorQuotient_iff_idealCommutator_le (hmono (Fin.castSucc_le_succ k))).mp
          (hab k)
      rw [hk_succ, hk_cast] at hcomm_le
      have hij : derivedSeries A j ≤ I ⟨n - j, by omega⟩ := ih (Nat.le_of_succ_le hj)
      rw [derivedSeries_succ]
      exact (idealCommutator_mono hij hij).trans hcomm_le

end SolvableAndIdealChain

/-! ### 3. Closure Properties and Underlying Group Solubility -/

section ClosureAndGroups

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

/-- Every centrally nilpotent skew left brace is soluble. -/
instance IsCentrallyNilpotent.toIsSolvable [hA : IsCentrallyNilpotent A] : IsSolvable A := by
  obtain ⟨n, hn⟩ := isCentrallyNilpotent_iff_lowerCentralSeries.mp hA
  exact ⟨⟨n, le_bot_iff.mp (hn ▸ derivedSeries_le_lowerCentralSeries n)⟩⟩

/-- Every abelian skew left brace is soluble. -/
theorem IsAbelian.isSolvable (h : IsAbelian A) : IsSolvable A := by
  have : IsCentrallyNilpotent A := h.isCentrallyNilpotent
  infer_instance

/-- Every subbrace of a soluble skew left brace is soluble. -/
instance instIsSolvableSubtype [hA : IsSolvable A] (S : Subbrace A) : IsSolvable S := by
  obtain ⟨n, hn⟩ := (isSolvable_iff A).mp hA
  refine ⟨⟨n, eq_bot_iff.mpr fun x hx ↦ ?_⟩⟩
  have hmem : S.subtype x ∈ (derivedSeries A n).toSubbrace :=
    map_subtype_derivedSeries_le S n ⟨x, hx, rfl⟩
  rw [hn, Ideal.toSubbrace_bot, Subbrace.mem_bot] at hmem
  exact Ideal.mem_bot.mpr (S.subtype_injective hmem)

/-- Every ideal of a soluble skew left brace is soluble on its underlying subtype. -/
instance instIsSolvableIdealSubtype [IsSolvable A] (I : Ideal A) : IsSolvable I :=
  instIsSolvableSubtype I.toSubbrace

/-- Surjective skew left brace homomorphisms preserve solubility. -/
theorem IsSolvable.of_surjective [hA : IsSolvable A] (f : SkewLeftBraceHom A B)
    (hf : Function.Surjective f) : IsSolvable B := by
  obtain ⟨n, hn⟩ := (isSolvable_iff A).mp hA
  refine ⟨⟨n, ?_⟩⟩
  rw [← map_derivedSeries hf n, hn, eq_bot_iff]
  rintro _ ⟨a, ha, rfl⟩
  rw [Ideal.mem_bot.mp ha, f.map_zero]
  exact Ideal.mem_bot.mpr rfl

/-- Every quotient of a soluble skew left brace by an ideal is soluble. -/
instance instIsSolvableQuotient [IsSolvable A] (I : Ideal A) :
    IsSolvable (A ⧸ I.toAddSubgroup) :=
  IsSolvable.of_surjective (Ideal.Quotient.mk I) (Ideal.Quotient.mk_surjective I)

/-- Skew left brace isomorphisms preserve solubility. -/
theorem isSolvable_congr (e : SkewLeftBraceEquiv A B) : IsSolvable A ↔ IsSolvable B :=
  ⟨fun _ ↦ IsSolvable.of_surjective e.toSkewLeftBraceHom e.surjective,
   fun _ ↦ IsSolvable.of_surjective e.symm.toSkewLeftBraceHom e.symm.surjective⟩

/-- **Extension by an abelian ideal**: if $I$ is an abelian ideal of $A$ and the quotient skew left
brace $A / I$ is soluble, then $A$ is soluble. -/
theorem IsSolvable.of_isAbelian_ideal_of_quotient (I : Ideal A) (hI : IsAbelian I)
    [hQ : IsSolvable (A ⧸ I.toAddSubgroup)] : IsSolvable A := by
  obtain ⟨m, hm⟩ := (isSolvable_iff (A ⧸ I.toAddSubgroup)).mp hQ
  have hle : derivedSeries A m ≤ I := by
    intro a ha
    have hmap : Ideal.Quotient.mk I a ∈ (derivedSeries A m).map (Ideal.Quotient.mk_surjective I) :=
      ⟨a, ha, rfl⟩
    rwa [map_derivedSeries (Ideal.Quotient.mk_surjective I) m, hm, Ideal.mem_bot,
      Ideal.Quotient.mk_eq_zero_iff] at hmap
  refine ⟨⟨m + 1, le_bot_iff.mp ?_⟩⟩
  rw [derivedSeries_succ, ← idealCommutator_self_eq_bot_of_isAbelian hI]
  exact idealCommutator_mono hle hle

/-- Binary direct products of soluble skew left braces are soluble. -/
instance instIsSolvableProd [hA : IsSolvable A] [hB : IsSolvable B] : IsSolvable (A × B) := by
  obtain ⟨m, hm⟩ := (isSolvable_iff A).mp hA
  obtain ⟨n, hn⟩ := (isSolvable_iff B).mp hB
  refine ⟨⟨max m n, eq_bot_iff.mpr fun p hp ↦ ?_⟩⟩
  have hp1 : p.1 ∈ derivedSeries A (max m n) :=
    map_derivedSeries_le (SkewLeftBraceHom.fst A B) (max m n) ⟨p, hp, rfl⟩
  have hp2 : p.2 ∈ derivedSeries B (max m n) :=
    map_derivedSeries_le (SkewLeftBraceHom.snd A B) (max m n) ⟨p, hp, rfl⟩
  have h01 : p.1 = 0 :=
    Ideal.mem_bot.mp (hm ▸ derivedSeries_antitone (le_max_left m n) hp1)
  have h02 : p.2 = 0 :=
    Ideal.mem_bot.mp (hn ▸ derivedSeries_antitone (le_max_right m n) hp2)
  exact Ideal.mem_bot.mpr (Prod.ext h01 h02)

private lemma addGroupDerivedSeries_le_derivedSeries (n : ℕ) :
    Subgroup.derivedSeries (Multiplicative A) n ≤ (derivedSeries A n).toAddSubgroup.toSubgroup := by
  induction n with
  | zero =>
    rw [Subgroup.derivedSeries_zero, derivedSeries_zero, Ideal.toAddSubgroup_top, map_top]
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ, Subgroup.commutator_le]
    intro x hx y hy
    have hx' : x.toAdd ∈ derivedSeries A n := ih hx
    have hy' : y.toAdd ∈ derivedSeries A n := ih hy
    have hmem : x.toAdd + y.toAdd - x.toAdd - y.toAdd ∈ derivedSeries A (n + 1) := by
      rw [derivedSeries_succ]
      exact addComm_mem_idealCommutator hx' hy'
    change (x * y * x⁻¹ * y⁻¹).toAdd ∈ derivedSeries A (n + 1)
    simpa [sub_eq_add_neg, add_assoc] using hmem

private lemma mulGroupDerivedSeries_le_derivedSeries (n : ℕ) :
    Subgroup.derivedSeries A n ≤ (derivedSeries A n).toSubgroup := by
  induction n with
  | zero =>
    rw [Subgroup.derivedSeries_zero, derivedSeries_zero, Ideal.toSubgroup_top]
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ, Subgroup.commutator_le]
    intro x hx y hy
    have hx' : x ∈ derivedSeries A n := ih hx
    have hy' : y ∈ derivedSeries A n := ih hy
    let K := derivedSeries A n
    let J := derivedSeries A (n + 1)
    have hJK : J ≤ K := derivedSeries_antitone (Nat.le_succ n)
    have hab : IsAbelian (Ideal.FactorQuotient K J) :=
      (isAbelian_factorQuotient_iff_idealCommutator_le hJK).mpr le_rfl
    let q := Ideal.Quotient.mk (J.comap K.subtype)
    have hqk : q ⟨x, hx'⟩ ∈ center (Ideal.FactorQuotient K J) :=
      (isAbelian_iff.mp hab) ▸ Ideal.mem_top _
    have hcomm : q ⟨x, hx'⟩ * q ⟨y, hy'⟩ = q ⟨y, hy'⟩ * q ⟨x, hx'⟩ :=
      (mem_center_iff.mp hqk).2.2 (q ⟨y, hy'⟩)
    have h1 : q ⟨x * y * x⁻¹ * y⁻¹,
        K.mul_mem' (K.mul_mem' (K.mul_mem' hx' hy') (K.inv_mem' hx')) (K.inv_mem' hy')⟩ = 1 := by
      change q (⟨x, hx'⟩ * ⟨y, hy'⟩ * ⟨x, hx'⟩⁻¹ * ⟨y, hy'⟩⁻¹) = 1
      rw [q.map_mul, q.map_mul, q.map_mul, q.map_inv, q.map_inv, hcomm]
      group
    exact (Ideal.Quotient.mk_eq_one_iff (J.comap K.subtype)).mp h1

/-- The additive group $(A, +)$ of a soluble skew left brace is a soluble group
(`Group.IsSolvable (Multiplicative A)`). -/
instance IsSolvable.isSolvable_addGroup [hA : IsSolvable A] :
    Group.IsSolvable (Multiplicative A) := by
  obtain ⟨n, hn⟩ := (isSolvable_iff A).mp hA
  refine ⟨⟨n, le_bot_iff.mp ?_⟩⟩
  have hle := addGroupDerivedSeries_le_derivedSeries (A := A) n
  rwa [hn, Ideal.toAddSubgroup_bot, map_bot] at hle

/-- The multiplicative group $(A, \cdot)$ of a soluble skew left brace is a soluble group
(`Group.IsSolvable A`). -/
instance IsSolvable.isSolvable_mulGroup [hA : IsSolvable A] : Group.IsSolvable A := by
  obtain ⟨n, hn⟩ := (isSolvable_iff A).mp hA
  refine ⟨⟨n, le_bot_iff.mp ?_⟩⟩
  have hle := mulGroupDerivedSeries_le_derivedSeries (A := A) n
  rwa [hn, Ideal.toSubgroup_bot] at hle

end ClosureAndGroups

/-! ### 4. Minimal Ideals of Soluble Skew Braces and Simple Soluble Skew Braces -/

section MinimalAndSimple

variable {A : Type*} [SkewLeftBrace A]

/-- Every minimal ideal $M$ of a soluble skew left brace $A$ is an abelian skew left brace. -/
theorem Ideal.IsMinimal.isAbelian_of_isSolvable [hA : IsSolvable A] {M : Ideal A}
    (hM : SkewLeftBrace.Ideal.IsMinimal M) : IsAbelian M := by
  obtain ⟨n, hn⟩ := (isSolvable_iff A).mp hA
  have hnot_all : ¬ ∀ k : ℕ, M ≤ derivedSeries A k := fun hall ↦
    hM.ne_bot (le_bot_iff.mp (hn ▸ hall n))
  push Not at hnot_all
  classical
  let m := Nat.find hnot_all
  have hm_not : ¬ M ≤ derivedSeries A m := Nat.find_spec hnot_all
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0
    exact hm_not (hm_zero ▸ le_top)
  let k := m - 1
  have hk_succ : k + 1 = m := Nat.sub_add_cancel hm_pos
  have hk_le : M ≤ derivedSeries A k := by
    by_contra hnk
    exact Nat.find_min hnot_all (by omega) hnk
  have hinf_eq : M ⊓ derivedSeries A (k + 1) = ⊥ := by
    rcases hM.eq_bot_or_eq_self inf_le_left with hbot | hself
    · exact hbot
    · exfalso
      apply hm_not
      rw [← hk_succ]
      exact hself ▸ inf_le_right
  have hcomm_bot : idealCommutator M M = ⊥ := by
    refine le_bot_iff.mp ?_
    rw [← hinf_eq]
    refine le_inf (idealCommutator_le_left M M) ?_
    rw [derivedSeries_succ]
    exact idealCommutator_mono hk_le hk_le
  have hab_fq : IsAbelian (Ideal.FactorQuotient M ⊥) :=
    (isAbelian_factorQuotient_iff_idealCommutator_le bot_le).mpr hcomm_bot.le
  exact (isAbelian_congr (factorQuotientBotEquiv M)).mp hab_fq

private lemma pow_eq_nsmul_of_isTrivial {B : Type*} [SkewLeftBrace B] (hB : IsTrivial B)
    (u : B) (k : ℕ) : u ^ k = k • u := by
  induction k with
  | zero => rw [pow_zero, zero_nsmul, one_eq_zero]
  | succ k ih => rw [pow_succ, hB, ih, succ_nsmul]

private lemma nsmul_neg_eq {G : Type*} [AddGroup G] (k : ℕ) (x : G) :
    k • (-x) = -(k • x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, ih, succ_nsmul', neg_add_rev]

private lemma lambdaFun_nsmul {B : Type*} [SkewLeftBrace B] (b x : B) (k : ℕ) :
    lambdaFun b (k • x) = k • lambdaFun b x := by
  induction k with
  | zero => rw [zero_nsmul, zero_nsmul, lambdaFun_zero_right]
  | succ k ih => rw [succ_nsmul, lambdaFun_add, ih, succ_nsmul]

/-- **Structure of minimal ideals in finite soluble skew left braces**: if $M$ is a minimal ideal of
a finite soluble skew left brace $A$, then $M$ is abelian and there exist a prime $q$ and a positive
integer $n \ge 1$ such that $|M| = q^n$, $q \cdot x = 0$, and $x^q = 1$ for every $x \in M$. -/
theorem Ideal.IsMinimal.exists_prime_pow_of_isSolvable [Finite A] [IsSolvable A] {M : Ideal A}
    (hM : SkewLeftBrace.Ideal.IsMinimal M) :
    ∃ q n : ℕ, q.Prime ∧ 0 < n ∧ Nat.card M = q ^ n ∧
      (∀ x : M, q • x = 0) ∧ (∀ x : M, x ^ q = 1) := by
  have hab : IsAbelian M := Ideal.IsMinimal.isAbelian_of_isSolvable hM
  have htriv : IsTrivial M := hab.isTrivial
  have hcommM : ∀ x y : M, x + y = y + x := fun x y ↦
    (mem_center_iff_eq.mp ((isAbelian_iff.mp hab) ▸ Ideal.mem_top x) y).2.1
  have hntM : Nontrivial M := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    refine hM.ne_bot (Ideal.ext fun a ↦ ⟨fun ha ↦ Ideal.mem_bot.mpr ?_,
      fun ha ↦ (Ideal.mem_bot.mp ha).symm ▸ M.zero_mem'⟩)
    exact congrArg Subtype.val (hsub.elim ⟨a, ha⟩ ⟨0, M.zero_mem'⟩)
  have hcard_gt : 1 < Nat.card M := Finite.one_lt_card_iff_nontrivial.mpr hntM
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hcard_gt.ne'
  have hpow_eq : ∀ u : M, u ^ q = q • u := fun u ↦ pow_eq_nsmul_of_isTrivial htriv u q
  have hval_pow : ∀ u : M, (u ^ q : M).val = u.val ^ q := fun u ↦ M.subtype.toMonoidHom.map_pow u q
  have hval_nsmul : ∀ u : M, (q • u : M).val = q • u.val := fun u ↦
    map_nsmul M.subtype.toAddMonoidHom q u
  have hM_pow_eq_nsmul : ∀ a ∈ M, a ^ q = q • a := fun a ha ↦ by
    rw [← hval_pow ⟨a, ha⟩, hpow_eq ⟨a, ha⟩, hval_nsmul ⟨a, ha⟩]
  let T : AddSubgroup A :=
    { carrier := {x : A | x ∈ M ∧ q • x = 0}
      zero_mem' := ⟨M.zero_mem', nsmul_zero q⟩
      add_mem' := fun {x y} hx hy ↦ ⟨M.add_mem' hx.1 hy.1, by
        have hcomm_xy : Commute (Multiplicative.ofAdd (⟨x, hx.1⟩ : M))
            (Multiplicative.ofAdd (⟨y, hy.1⟩ : M)) :=
          congrArg Multiplicative.ofAdd (hcommM ⟨x, hx.1⟩ ⟨y, hy.1⟩)
        have hsum : q • (⟨x, hx.1⟩ + ⟨y, hy.1⟩ : M) = q • (⟨x, hx.1⟩ : M) + q • ⟨y, hy.1⟩ := by
          have hp := hcomm_xy.mul_pow q
          exact Multiplicative.ofAdd.injective hp
        have hval := congrArg Subtype.val hsum
        change q • (x + y) = q • x + q • y at hval
        rw [hval, hx.2, hy.2, add_zero]⟩
      neg_mem' := fun {x} hx ↦ ⟨M.neg_mem' hx.1, by rw [nsmul_neg_eq, hx.2, neg_zero]⟩ }
  have hT_lam : ∀ b : A, ∀ x ∈ T, lambdaFun b x ∈ T := fun b x hx ↦
    ⟨M.lambdaFun_mem b hx.1, by rw [← lambdaFun_nsmul, hx.2, lambdaFun_zero_right]⟩
  let S : Subbrace A := Subbrace.ofLambdaInvariant T hT_lam
  have hS_addNorm : S.toAddSubgroup.Normal := ⟨fun x hx b ↦
    ⟨M.add_conj_mem hx.1 b, by
      have hconj_nsmul : ∀ k : ℕ, k • (b + x + -b) = b + k • x + -b := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [succ_nsmul, ih, succ_nsmul]
          simp only [add_assoc, neg_add_cancel_left]
      rw [hconj_nsmul q, hx.2, add_zero, add_neg_cancel]⟩⟩
  have hS_mulNorm : S.toSubgroup.Normal := ⟨fun x hx b ↦ by
    have hconjM : b * x * b⁻¹ ∈ M := M.mul_conj_mem hx.1 b
    refine ⟨hconjM, ?_⟩
    rw [← hM_pow_eq_nsmul _ hconjM, conj_pow, hM_pow_eq_nsmul x hx.1, hx.2, ← one_eq_zero,
      mul_one, mul_inv_cancel, one_eq_zero]⟩
  let K : Ideal A := Ideal.ofSubbrace S
    ⟨⟨Subbrace.isLeftIdeal_ofLambdaInvariant T hT_lam, hS_addNorm⟩, hS_mulNorm⟩
  have hKM : K ≤ M := fun _ hx ↦ hx.1
  have hK_ne_bot : K ≠ ⊥ := by
    have : Fact q.Prime := ⟨hq_prime⟩
    obtain ⟨u, hu⟩ := exists_prime_addOrderOf_dvd_card' (G := M) q hq_dvd
    have hu_ne : (u : A) ≠ 0 := by
      intro hu0
      have hu_zero : u = 0 := Subtype.ext hu0
      rw [hu_zero, addOrderOf_zero] at hu
      exact hq_prime.ne_one hu.symm
    have hu_q : q • (u : A) = 0 := by
      have h1 : q • u = 0 := hu ▸ addOrderOf_nsmul_eq_zero u
      exact (hval_nsmul u).symm.trans (congrArg Subtype.val h1)
    have huK : (u : A) ∈ K := ⟨u.property, hu_q⟩
    intro hKbot
    exact hu_ne (Ideal.mem_bot.mp (hKbot ▸ huK))
  have hKM_eq : K = M := (hM.eq_bot_or_eq_self hKM).resolve_left hK_ne_bot
  have hq_tors : ∀ x : M, q • x = 0 := fun x ↦ by
    have hxK : (x : A) ∈ K := hKM_eq.symm ▸ x.property
    exact Subtype.ext ((hval_nsmul x).trans hxK.2)
  have hq_pow_one : ∀ x : M, x ^ q = 1 := fun x ↦ by
    rw [hpow_eq x, hq_tors x, one_eq_zero]
  have hpG : IsPGroup q M := fun x ↦ ⟨1, by rw [pow_one, hq_pow_one x]⟩
  have : Fact q.Prime := ⟨hq_prime⟩
  obtain ⟨n, hn_pos, hcard_eq⟩ := (hpG.nontrivial_iff_card (G := M)).mp hntM
  exact ⟨q, n, hq_prime, hn_pos, hcard_eq, hq_tors, hq_pow_one⟩

/-- **Finite simple soluble skew left braces**: every finite simple soluble skew left brace is
abelian and has prime cardinality. -/
theorem isAbelian_and_prime_natCard_of_isSimple_of_isSolvable [Finite A] [IsSolvable A]
    (hS : IsSimple A) : IsAbelian A ∧ (Nat.card A).Prime := by
  let _ : Nontrivial A := hS.nontrivial
  have htop_min : SkewLeftBrace.Ideal.IsMinimal (⊤ : Ideal A) := by
    refine ⟨?_, fun K _ ↦ hS.eq_bot_or_eq_top K⟩
    intro hEq
    obtain ⟨a, b, hab⟩ := exists_pair_ne A
    have ha : a = 0 := Ideal.mem_bot.mp (hEq ▸ Ideal.mem_top a)
    have hb : b = 0 := Ideal.mem_bot.mp (hEq ▸ Ideal.mem_top b)
    exact hab (ha.trans hb.symm)
  have habA : IsAbelian A :=
    (isAbelian_congr subbraceEquivTop).mp (Ideal.IsMinimal.isAbelian_of_isSolvable htop_min)
  have hcard_gt : 1 < Nat.card A := Finite.one_lt_card_iff_nontrivial.mpr hS.nontrivial
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hcard_gt.ne'
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨x, hx_ord⟩ := exists_prime_addOrderOf_dvd_card' (G := A) p hp_dvd
  have hcommA : ∀ a b : A, a + b = b + a := fun a b ↦
    (mem_center_iff_eq.mp ((isAbelian_iff.mp habA) ▸ Ideal.mem_top a) b).2.1
  have htrivA : IsTrivial A := habA.isTrivial
  let H : AddSubgroup A := AddSubgroup.zmultiples x
  have hH_lam : ∀ a : A, ∀ y ∈ H, lambdaFun a y ∈ H := fun a y hy ↦ by
    have hly : lambdaFun a y = y := by
      rw [lambdaFun_apply, htrivA a y, neg_add_cancel_left]
    rwa [hly]
  let SH : Subbrace A := Subbrace.ofLambdaInvariant H hH_lam
  have hSH_ideal : SH.IsIdeal := by
    refine (Subbrace.isIdeal_iff_starSubgroup_both SH).mpr ⟨⟨fun y hy g ↦ ?_⟩, ?_, ?_⟩
    · have hconj : g + y + -g = y := by rw [hcommA g y, add_assoc, add_neg_cancel, add_zero]
      rwa [hconj]
    · rw [starSubgroup_le_iff]
      intro a _ y _
      rw [isTrivial_iff_star_eq_zero.mp htrivA a y]
      exact zero_mem _
    · rw [starSubgroup_le_iff]
      intro y _ a _
      rw [isTrivial_iff_star_eq_zero.mp htrivA y a]
      exact zero_mem _
  let IH : Ideal A := Ideal.ofSubbrace SH hSH_ideal
  have hIH_ne_bot : IH ≠ ⊥ := by
    intro hbot
    have hx_mem : x ∈ IH := AddSubgroup.mem_zmultiples x
    have hx0 : x = 0 := Ideal.mem_bot.mp (hbot ▸ hx_mem)
    rw [hx0, addOrderOf_zero] at hx_ord
    exact hp_prime.ne_one hx_ord.symm
  have hIH_top : IH = ⊤ := (hS.eq_bot_or_eq_top IH).resolve_left hIH_ne_bot
  have hH_top : H = ⊤ := by
    change IH.toAddSubgroup = ⊤
    rw [hIH_top, Ideal.toAddSubgroup_top]
  have hcardA : Nat.card A = p := by
    calc
      Nat.card A = Nat.card (⊤ : AddSubgroup A) := (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
      _ = Nat.card H := by rw [hH_top]
      _ = p := by rw [Nat.card_zmultiples, hx_ord]
  exact ⟨habA, hcardA ▸ hp_prime⟩

/-- Every finite simple soluble skew left brace is abelian. -/
theorem IsSimple.isAbelian_of_isSolvable [Finite A] [IsSolvable A] (hS : IsSimple A) :
    IsAbelian A :=
  (isAbelian_and_prime_natCard_of_isSimple_of_isSolvable hS).1

/-- Every finite simple soluble skew left brace has prime cardinality. -/
theorem IsSimple.prime_natCard_of_isSolvable [Finite A] [IsSolvable A] (hS : IsSimple A) :
    (Nat.card A).Prime :=
  (isAbelian_and_prime_natCard_of_isSimple_of_isSolvable hS).2

end MinimalAndSimple

/-! ### 5. Separation Witness -/

section SeparationWitness

private abbrev Sym3Brace := TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))

private def sym3SignBraceHom :
    SkewLeftBraceHom Sym3Brace (TrivialSkewLeftBrace (Additive ℤˣ)) where
  toFun x := TrivialSkewLeftBrace.ofAdd (Additive.ofMul (Equiv.Perm.sign (Additive.toMul x.toAdd)))
  map_zero' := by
    apply TrivialSkewLeftBrace.ext; apply Additive.toMul.injective
    exact Equiv.Perm.sign.map_one (M := Equiv.Perm (Fin 3))
  map_add' x y := by
    apply TrivialSkewLeftBrace.ext; apply Additive.toMul.injective
    exact Equiv.Perm.sign.map_mul (Additive.toMul x.toAdd) (Additive.toMul y.toAdd)
  map_one' := by
    apply TrivialSkewLeftBrace.ext; apply Additive.toMul.injective
    change Equiv.Perm.sign (Additive.toMul (TrivialSkewLeftBrace.toAdd (1 : Sym3Brace))) =
      Additive.toMul (TrivialSkewLeftBrace.toAdd (1 : TrivialSkewLeftBrace (Additive ℤˣ)))
    rw [TrivialSkewLeftBrace.toAdd_one, TrivialSkewLeftBrace.toAdd_one]
    exact Equiv.Perm.sign.map_one (M := Equiv.Perm (Fin 3))
  map_mul' x y := by
    apply TrivialSkewLeftBrace.ext; apply Additive.toMul.injective
    exact Equiv.Perm.sign.map_mul (Additive.toMul x.toAdd) (Additive.toMul y.toAdd)

private lemma perm_fin3_comm_of_sign_eq_one :
    ∀ σ τ : Equiv.Perm (Fin 3),
      Equiv.Perm.sign σ = 1 → Equiv.Perm.sign τ = 1 → σ * τ = τ * σ := by
  decide

/-- **Separation witness (`IsSolvable` vs. `IsCentrallyNilpotent`)**: the trivial skew left brace
on $\mathrm{Sym}(3)$ (`TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))`) is finite,
nontrivial, and soluble of derived length $2$, yet is not centrally nilpotent. -/
theorem exists_nontrivial_isSolvable_not_isCentrallyNilpotent :
    ∃ (A : Type) (_ : SkewLeftBrace A) (_ : Finite A),
      Nontrivial A ∧ IsSolvable A ∧ ¬ IsCentrallyNilpotent A := by
  let K := sym3SignBraceHom.ker
  have habU : IsAbelian (TrivialSkewLeftBrace (Additive ℤˣ)) := by
    rw [isAbelian_iff_socle_eq_top, eq_top_iff]
    intro a _
    refine mem_socle_iff.mpr ⟨fun b ↦ ?_, fun b ↦ ?_⟩
    · rw [lambdaFun_apply, TrivialSkewLeftBrace.isTrivial a b, neg_add_cancel_left]
    · exact TrivialSkewLeftBrace.ext (add_comm a.toAdd b.toAdd)
  have hsurj : Function.Surjective sym3SignBraceHom := by
    rintro ⟨y⟩
    rcases Int.units_eq_one_or (Additive.toMul y) with h1 | h1
    · exact ⟨0, TrivialSkewLeftBrace.ext <| Additive.toMul.injective <| by
        rw [h1]; exact Equiv.Perm.sign.map_one (M := Equiv.Perm (Fin 3))⟩
    · exact ⟨TrivialSkewLeftBrace.ofAdd (Additive.ofMul (Equiv.swap 0 1)),
        TrivialSkewLeftBrace.ext <| Additive.toMul.injective <| by
          rw [h1]; change Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1; decide⟩
  have hQ_solv : IsSolvable (Sym3Brace ⧸ K.toAddSubgroup) :=
    (isSolvable_congr (sym3SignBraceHom.quotientKerEquivOfSurjective hsurj)).mpr habU.isSolvable
  have hcommK : ∀ x y : K, x + y = y + x := by
    rintro ⟨⟨x⟩, hx⟩ ⟨⟨y⟩, hy⟩
    apply Subtype.ext
    apply TrivialSkewLeftBrace.ext
    apply Additive.toMul.injective
    have hx' : Equiv.Perm.sign (Additive.toMul x) = 1 :=
      Additive.ofMul.injective (congrArg TrivialSkewLeftBrace.toAdd hx)
    have hy' : Equiv.Perm.sign (Additive.toMul y) = 1 :=
      Additive.ofMul.injective (congrArg TrivialSkewLeftBrace.toAdd hy)
    exact perm_fin3_comm_of_sign_eq_one (Additive.toMul x) (Additive.toMul y) hx' hy'
  have habK : IsAbelian K := by
    rw [isAbelian_iff_socle_eq_top, eq_top_iff]
    intro x _
    refine mem_socle_iff.mpr ⟨fun y ↦ ?_, fun y ↦ hcommK x y⟩
    have htrivK : IsTrivial K := TrivialSkewLeftBrace.isTrivial.subbrace K.toSubbrace
    rw [lambdaFun_apply, htrivK x y, neg_add_cancel_left]
  have hsolv : IsSolvable Sym3Brace := IsSolvable.of_isAbelian_ideal_of_quotient K habK
  have hnot_cent : ¬ IsCentrallyNilpotent Sym3Brace := by
    intro hcent
    have : Group.IsNilpotent (Multiplicative Sym3Brace) := hcent.isNilpotent_addGroup
    let e : Multiplicative Sym3Brace ≃* Equiv.Perm (Fin 3) :=
      { toFun := fun x ↦ Additive.toMul x.toAdd.toAdd
        invFun := fun σ ↦ Multiplicative.ofAdd (TrivialSkewLeftBrace.ofAdd (Additive.ofMul σ))
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    have : Group.IsNilpotent (Equiv.Perm (Fin 3)) :=
      Group.nilpotent_of_surjective e.toMonoidHom e.surjective
    exact Group.not_isPiNilpotent_three_perm_fin_three.2.2 (IsNilpotent.isPiNilpotent {3})
  exact ⟨Sym3Brace, inferInstance, inferInstance, inferInstance, hsolv, hnot_cent⟩

end SeparationWitness

end SkewLeftBrace
