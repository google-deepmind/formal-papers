module

public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import PaperLib.InformationTheory.Coding.RadixWeight
public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.Algebra.Polynomial.Div

/-!
# Repeated-Root Cyclic Codes, Reduced Generator Polynomials, and Distance Bounds

This module develops the structural and minimum-distance theory of repeated-root cyclic codes of
length $l p^e$ over a field $F$ of prime characteristic $p$ with $\gcd(l, p) = 1$, including
simple-root vs. repeated-root constacyclic predicates, the reduced generator polynomials
$\overline{g}_t = \gcd(g, (X^l - 1)^{t+1}) / \gcd(g, (X^l - 1)^t)$, reduced cyclic codes
$\overline{\mathcal{C}}_t$, the minimum-weight codeword factorization theorem, and the Castagnoli–
Massey–Schoeller–von Seemann / Massey–Costello–Justesen minimum Hamming distance formula
$d_H(\mathcal{C}) = \min_{0 \le t < p^e} P_t \cdot d(\overline{\mathcal{C}}_t)$.

## Main declarations

* `InformationTheory.IsSimpleRootConstacyclicCode`,
  `InformationTheory.isSimpleRootConstacyclicCode_def`,
  `InformationTheory.isSimpleRootConstacyclicCode_iff`,
  `InformationTheory.IsRepeatedRootConstacyclicCode`,
  `InformationTheory.isRepeatedRootConstacyclicCode_def`,
  `InformationTheory.isRepeatedRootConstacyclicCode_iff`,
  `InformationTheory.not_isSimpleRoot_and_isRepeatedRootConstacyclicCode`: predicates
  distinguishing simple-root ($\gcd(n, p) = 1$) and repeated-root ($p \mid n$) constacyclic
  codes in prime characteristic $p$.
* `InformationTheory.reducedGenPoly`, `InformationTheory.reducedGenPoly_def`,
  `InformationTheory.reducedCyclicCode`, `InformationTheory.reducedCyclicCode_def`,
  `InformationTheory.reducedCodeDist`, `InformationTheory.reducedCodeDist_def`,
  `InformationTheory.monic_reducedGenPoly`, `InformationTheory.reducedGenPoly_dvd_X_pow_sub_one`,
  `InformationTheory.isCyclicCode_reducedCyclicCode`,
  `InformationTheory.reducedGenPoly_dvd_of_dvd_X_pow_sub_one_pow_mul`,
  `InformationTheory.reducedGenPoly_dvd_modByMonic_of_dvd_X_pow_sub_one_pow_mul`,
  `InformationTheory.reducedGenPoly_succ_dvd`,
  `InformationTheory.dvd_X_pow_sub_one_pow_mul_reducedGenPoly_pow`,
  `InformationTheory.reducedCyclicCode_eq_top_of_eq_one`,
  `InformationTheory.reducedCodeDist_eq_one_of_reducedGenPoly_eq_one`,
  `InformationTheory.reducedGenPoly_pow_mul_pow_of_mul_eq`,
  `InformationTheory.reducedGenPoly_X_pow_sub_one_pow`: reduced generator polynomials, reduced
  cyclic codes, divisibility chains, and coprime factor formulas.
* `InformationTheory.repeatedRootCyclicCode_minWeight_factorization`,
  `InformationTheory.repeatedRootCyclicCode_hammingMinDist`: minimum-weight codeword factorization
  and exact repeated-root minimum Hamming distance formula.
* `InformationTheory.repeatedRootCyclicCode_witness_len_four_zmod_two`,
  `InformationTheory.repeatedRootCyclicCode_witness_len_twelve_zmod_two`: concrete finite-field
  witnesses over `ZMod 2`.

## References

* Junru Ma, Jinquan Luo, *MDS Symbol-Pair Codes from Repeated-Root Cyclic Codes*,
  arXiv:2012.05050 (2020) (source licensed under CC BY 4.0).
-/

public section

open Finset Polynomial

namespace InformationTheory

section SimpleAndRepeatedRoot

/-- A length-`n` `η`-constacyclic code `C` in prime characteristic `p` is **simple-root** if
`Nat.Coprime n p`. -/
def IsSimpleRootConstacyclicCode (p : ℕ) {R : Type*} [Semiring R] {n : ℕ} (η : Rˣ)
    (C : TauCeti.LinearCode R (Fin n)) : Prop :=
  CharP R p ∧ p.Prime ∧ TauCeti.IsConstacyclicCode η C ∧ Nat.Coprime n p

/-- Definitional expansion of `IsSimpleRootConstacyclicCode`. -/
theorem isSimpleRootConstacyclicCode_def (p : ℕ) {R : Type*} [Semiring R] {n : ℕ} (η : Rˣ)
    (C : TauCeti.LinearCode R (Fin n)) :
    IsSimpleRootConstacyclicCode p η C =
      (CharP R p ∧ p.Prime ∧ TauCeti.IsConstacyclicCode η C ∧ Nat.Coprime n p) := by
  rfl

/-- Characterization of `IsSimpleRootConstacyclicCode`. -/
@[simp, grind =] theorem isSimpleRootConstacyclicCode_iff {p : ℕ} {R : Type*} [Semiring R]
    [hchar : CharP R p] [hp : Fact p.Prime] {n : ℕ} {η : Rˣ}
    {C : TauCeti.LinearCode R (Fin n)} :
    IsSimpleRootConstacyclicCode p η C ↔ TauCeti.IsConstacyclicCode η C ∧ Nat.Coprime n p :=
  ⟨fun ⟨_, _, hC, hcop⟩ ↦ ⟨hC, hcop⟩, fun ⟨hC, hcop⟩ ↦ ⟨hchar, hp.out, hC, hcop⟩⟩

/-- A length-`n` `η`-constacyclic code `C` in prime characteristic `p` is **repeated-root** if
`p ∣ n`. -/
def IsRepeatedRootConstacyclicCode (p : ℕ) {R : Type*} [Semiring R] {n : ℕ} (η : Rˣ)
    (C : TauCeti.LinearCode R (Fin n)) : Prop :=
  CharP R p ∧ p.Prime ∧ TauCeti.IsConstacyclicCode η C ∧ p ∣ n

/-- Definitional expansion of `IsRepeatedRootConstacyclicCode`. -/
theorem isRepeatedRootConstacyclicCode_def (p : ℕ) {R : Type*} [Semiring R] {n : ℕ} (η : Rˣ)
    (C : TauCeti.LinearCode R (Fin n)) :
    IsRepeatedRootConstacyclicCode p η C =
      (CharP R p ∧ p.Prime ∧ TauCeti.IsConstacyclicCode η C ∧ p ∣ n) := by
  rfl

/-- Characterization of `IsRepeatedRootConstacyclicCode`. -/
@[simp, grind =] theorem isRepeatedRootConstacyclicCode_iff {p : ℕ} {R : Type*} [Semiring R]
    [hchar : CharP R p] [hp : Fact p.Prime] {n : ℕ} {η : Rˣ}
    {C : TauCeti.LinearCode R (Fin n)} :
    IsRepeatedRootConstacyclicCode p η C ↔ TauCeti.IsConstacyclicCode η C ∧ p ∣ n :=
  ⟨fun ⟨_, _, hC, hdvd⟩ ↦ ⟨hC, hdvd⟩, fun ⟨hC, hdvd⟩ ↦ ⟨hchar, hp.out, hC, hdvd⟩⟩

/-- No constacyclic code in prime characteristic `p` is simultaneously simple-root and
repeated-root. -/
theorem not_isSimpleRoot_and_isRepeatedRootConstacyclicCode {p : ℕ} {R : Type*} [Semiring R]
    {n : ℕ} {η : Rˣ} {C : TauCeti.LinearCode R (Fin n)} :
    ¬ (IsSimpleRootConstacyclicCode p η C ∧ IsRepeatedRootConstacyclicCode p η C) := by
  rintro ⟨⟨_, hp, _, hcop⟩, ⟨_, _, _, hdvd⟩⟩
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hdvd dvd_rfl)

end SimpleAndRepeatedRoot

section ReducedGenPoly

/-- The `t`-th reduced generator polynomial
`ḡ_t = gcd(g, (X^l - 1)^{t+1}) / gcd(g, (X^l - 1)^t)`. -/
noncomputable def reducedGenPoly {F : Type*} [Field F] [DecidableEq F] (l : ℕ) (g : F[X])
    (t : ℕ) : F[X] :=
  normalize (EuclideanDomain.gcd g ((X ^ l - 1) ^ (t + 1))) /ₘ
    normalize (EuclideanDomain.gcd g ((X ^ l - 1) ^ t))

/-- Definitional expansion of `reducedGenPoly`. -/
theorem reducedGenPoly_def {F : Type*} [Field F] [DecidableEq F] (l : ℕ) (g : F[X]) (t : ℕ) :
    reducedGenPoly l g t =
      normalize (EuclideanDomain.gcd g ((X ^ l - 1) ^ (t + 1))) /ₘ
        normalize (EuclideanDomain.gcd g ((X ^ l - 1) ^ t)) := by
  rfl

/-- The `t`-th reduced cyclic code `C̄_t` of length `l` generated by `reducedGenPoly l g t`. -/
noncomputable def reducedCyclicCode {F : Type*} [Field F] [DecidableEq F] (l : ℕ) (g : F[X])
    (t : ℕ) : TauCeti.LinearCode F (Fin l) :=
  TauCeti.cyclicCodeOfGenPoly l (reducedGenPoly l g t)

/-- Definitional expansion of `reducedCyclicCode`. -/
theorem reducedCyclicCode_def {F : Type*} [Field F] [DecidableEq F] (l : ℕ) (g : F[X]) (t : ℕ) :
    reducedCyclicCode l g t = TauCeti.cyclicCodeOfGenPoly l (reducedGenPoly l g t) := by
  rfl

/-- Extended minimum Hamming distance `d(C̄_t) : WithTop ℕ` (`⊤` when `reducedGenPoly l g t = X^l -
1`). -/
noncomputable def reducedCodeDist {F : Type*} [Field F] [DecidableEq F] (l : ℕ) (g : F[X])
    (t : ℕ) : WithTop ℕ :=
  if reducedGenPoly l g t = X ^ l - 1 then ⊤
  else ((reducedCyclicCode l g t : Set (Fin l → F)).hammingMinDist : WithTop ℕ)

/-- Definitional expansion of `reducedCodeDist`. -/
theorem reducedCodeDist_def {F : Type*} [Field F] [DecidableEq F] (l : ℕ) (g : F[X]) (t : ℕ) :
    reducedCodeDist l g t =
      if reducedGenPoly l g t = X ^ l - 1 then ⊤
      else ((reducedCyclicCode l g t : Set (Fin l → F)).hammingMinDist : WithTop ℕ) := by
  rfl

private noncomputable def gcdNorm {F : Type*} [Field F] [DecidableEq F] (l : ℕ) (g : F[X])
    (m : ℕ) : F[X] :=
  normalize (EuclideanDomain.gcd g ((X ^ l - 1) ^ m))

private lemma monic_X_pow_sub_one {F : Type*} [Field F] {l : ℕ} (hl : 0 < l) :
    (X ^ l - 1 : F[X]).Monic := by
  have : NeZero l := ⟨Nat.ne_of_gt hl⟩
  simpa only [C_1] using monic_X_pow_sub_C (1 : F) (NeZero.ne l)

private lemma monic_gcdNorm {F : Type*} [Field F] [DecidableEq F] {l : ℕ} (hl : 0 < l)
    (g : F[X]) (m : ℕ) : (gcdNorm l g m).Monic := by
  refine Polynomial.monic_normalize (fun h0 ↦ ?_)
  have hdvd : EuclideanDomain.gcd g ((X ^ l - 1) ^ m) ∣ (X ^ l - 1 : F[X]) ^ m :=
    EuclideanDomain.gcd_dvd_right g ((X ^ l - 1) ^ m)
  rw [h0, zero_dvd_iff] at hdvd
  exact ((monic_X_pow_sub_one hl).pow m).ne_zero hdvd

private lemma gcdNorm_dvd_left {F : Type*} [Field F] [DecidableEq F] (l : ℕ) (g : F[X])
    (m : ℕ) : gcdNorm l g m ∣ g :=
  (associated_normalize _).symm.dvd.trans (EuclideanDomain.gcd_dvd_left g ((X ^ l - 1) ^ m))

private lemma gcdNorm_dvd_right {F : Type*} [Field F] [DecidableEq F] (l : ℕ) (g : F[X])
    (m : ℕ) : gcdNorm l g m ∣ (X ^ l - 1) ^ m :=
  (associated_normalize _).symm.dvd.trans (EuclideanDomain.gcd_dvd_right g ((X ^ l - 1) ^ m))

private lemma dvd_gcdNorm {F : Type*} [Field F] [DecidableEq F] {l : ℕ} {g d : F[X]} {m : ℕ}
    (h1 : d ∣ g) (h2 : d ∣ (X ^ l - 1) ^ m) : d ∣ gcdNorm l g m :=
  (EuclideanDomain.dvd_gcd h1 h2).trans (associated_normalize _).dvd

private lemma dvd_gcdNorm_mul {F : Type*} [Field F] [DecidableEq F] {l : ℕ} (g : F[X]) (m : ℕ)
    {d c : F[X]} (h1 : d ∣ g * c) (h2 : d ∣ (X ^ l - 1) ^ m * c) : d ∣ gcdNorm l g m * c := by
  have hbez := EuclideanDomain.gcd_eq_gcd_ab g ((X ^ l - 1) ^ m)
  have hdvd_gcd : d ∣ EuclideanDomain.gcd g ((X ^ l - 1) ^ m) * c := by
    have heq : EuclideanDomain.gcd g ((X ^ l - 1) ^ m) * c =
        (g * c) * EuclideanDomain.gcdA g ((X ^ l - 1) ^ m) +
          ((X ^ l - 1) ^ m * c) * EuclideanDomain.gcdB g ((X ^ l - 1) ^ m) := by
      rw [hbez]; ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  exact dvd_trans hdvd_gcd (mul_dvd_mul_right (associated_normalize _).dvd c)

private lemma gcdNorm_mul_reducedGenPoly {F : Type*} [Field F] [DecidableEq F] {l : ℕ}
    (hl : 0 < l) (g : F[X]) (t : ℕ) :
    gcdNorm l g t * reducedGenPoly l g t = gcdNorm l g (t + 1) := by
  have hdvd : gcdNorm l g t ∣ gcdNorm l g (t + 1) :=
    dvd_gcdNorm (gcdNorm_dvd_left l g t)
      ((gcdNorm_dvd_right l g t).trans (pow_dvd_pow (X ^ l - 1) (Nat.le_succ t)))
  have hmod : gcdNorm l g (t + 1) %ₘ gcdNorm l g t = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd (monic_gcdNorm hl g t)).mpr hdvd
  have hdiv := Polynomial.modByMonic_add_div (gcdNorm l g (t + 1)) (gcdNorm l g t)
  rwa [hmod, zero_add] at hdiv

/-- For `0 < l`, `reducedGenPoly l g t` is monic. -/
theorem monic_reducedGenPoly {F : Type*} [Field F] [DecidableEq F] {l : ℕ} (hl : 0 < l)
    (g : F[X]) (t : ℕ) : (reducedGenPoly l g t).Monic := by
  have hprod : (gcdNorm l g t * reducedGenPoly l g t).Monic := by
    rw [gcdNorm_mul_reducedGenPoly hl]; exact monic_gcdNorm hl g (t + 1)
  exact (monic_gcdNorm hl g t).of_mul_monic_left hprod

/-- For `0 < l`, `reducedGenPoly l g t` divides `X ^ l - 1`. -/
theorem reducedGenPoly_dvd_X_pow_sub_one {F : Type*} [Field F] [DecidableEq F] {l : ℕ}
    (hl : 0 < l) (g : F[X]) (t : ℕ) : reducedGenPoly l g t ∣ X ^ l - 1 := by
  have hdvd : gcdNorm l g (t + 1) ∣ gcdNorm l g t * (X ^ l - 1) := by
    refine dvd_gcdNorm_mul g t ((gcdNorm_dvd_left l g (t + 1)).trans (dvd_mul_right g _))
      (by rw [← pow_succ]; exact gcdNorm_dvd_right l g (t + 1))
  rw [← gcdNorm_mul_reducedGenPoly hl] at hdvd
  exact (mul_dvd_mul_iff_left (monic_gcdNorm hl g t).ne_zero).mp hdvd

/-- For `0 < l`, `reducedCyclicCode l g t` is a cyclic code of length `l`. -/
theorem isCyclicCode_reducedCyclicCode {F : Type*} [Field F] [DecidableEq F] {l : ℕ}
    (hl : 0 < l) (g : F[X]) (t : ℕ) : TauCeti.IsCyclicCode (reducedCyclicCode l g t) := by
  have : NeZero l := ⟨Nat.ne_of_gt hl⟩
  exact TauCeti.isCyclicCode_cyclicCodeOfGenPoly (reducedGenPoly_dvd_X_pow_sub_one hl g t)

/-- If `g ∣ (X ^ l - 1) ^ t * v` (`0 < l`), then `reducedGenPoly l g t ∣ v`. -/
theorem reducedGenPoly_dvd_of_dvd_X_pow_sub_one_pow_mul {F : Type*} [Field F] [DecidableEq F]
    {l : ℕ} (hl : 0 < l) {g v : F[X]} {t : ℕ} (hgv : g ∣ (X ^ l - 1) ^ t * v) :
    reducedGenPoly l g t ∣ v := by
  have hdvd : gcdNorm l g (t + 1) ∣ gcdNorm l g t * v :=
    dvd_gcdNorm_mul g t ((gcdNorm_dvd_left l g (t + 1)).trans (dvd_mul_right g v))
      ((gcdNorm_dvd_left l g (t + 1)).trans hgv)
  rw [← gcdNorm_mul_reducedGenPoly hl] at hdvd
  exact (mul_dvd_mul_iff_left (monic_gcdNorm hl g t).ne_zero).mp hdvd

/-- If `g ∣ (X ^ l - 1) ^ t * v` (`0 < l`), then `reducedGenPoly l g t ∣ v %ₘ (X ^ l - 1)`. -/
theorem reducedGenPoly_dvd_modByMonic_of_dvd_X_pow_sub_one_pow_mul {F : Type*} [Field F]
    [DecidableEq F] {l : ℕ} (hl : 0 < l) {g v : F[X]} {t : ℕ} (hgv : g ∣ (X ^ l - 1) ^ t * v) :
    reducedGenPoly l g t ∣ v %ₘ (X ^ l - 1) := by
  have hrem : v %ₘ (X ^ l - 1) = v - (X ^ l - 1) * (v /ₘ (X ^ l - 1)) :=
    eq_sub_of_add_eq (Polynomial.modByMonic_add_div v (X ^ l - 1))
  rw [hrem]
  exact dvd_sub (reducedGenPoly_dvd_of_dvd_X_pow_sub_one_pow_mul hl hgv)
    (dvd_mul_of_dvd_left (reducedGenPoly_dvd_X_pow_sub_one hl g t) _)

/-- For `0 < l`, `reducedGenPoly l g (t + 1) ∣ reducedGenPoly l g t`. -/
theorem reducedGenPoly_succ_dvd {F : Type*} [Field F] [DecidableEq F] {l : ℕ} (hl : 0 < l)
    (g : F[X]) (t : ℕ) : reducedGenPoly l g (t + 1) ∣ reducedGenPoly l g t := by
  set d₀ := gcdNorm l g t
  set d₁ := gcdNorm l g (t + 1)
  set d₂ := gcdNorm l g (t + 2)
  have h1 : d₀ * d₂ ∣ g * d₁ := by
    rw [mul_comm g d₁]
    exact dvd_gcdNorm_mul g (t + 1)
      (mul_dvd_mul (gcdNorm_dvd_left l g t) (gcdNorm_dvd_left l g (t + 2)))
      (mul_dvd_mul ((gcdNorm_dvd_right l g t).trans (pow_dvd_pow (X ^ l - 1) (Nat.le_succ t)))
        (gcdNorm_dvd_left l g (t + 2)))
  have h2 : d₀ * d₂ ∣ (X ^ l - 1) ^ (t + 1) * d₁ := by
    rw [mul_comm _ d₁]
    refine dvd_gcdNorm_mul g (t + 1) ?_ ?_
    · rw [mul_comm g ((X ^ l - 1) ^ (t + 1))]
      exact mul_dvd_mul
        ((gcdNorm_dvd_right l g t).trans (pow_dvd_pow (X ^ l - 1) (Nat.le_succ t)))
        (gcdNorm_dvd_left l g (t + 2))
    · have hexp : (X ^ l - 1 : F[X]) ^ t * (X ^ l - 1) ^ (t + 2) =
          (X ^ l - 1) ^ (t + 1) * (X ^ l - 1) ^ (t + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [← hexp]
      exact mul_dvd_mul (gcdNorm_dvd_right l g t) (gcdNorm_dvd_right l g (t + 2))
  have h3 : d₀ * d₂ ∣ d₁ * d₁ := dvd_gcdNorm_mul g (t + 1) h1 h2
  have hd₂_eq : d₀ * d₂ = (d₀ * d₁) * reducedGenPoly l g (t + 1) := by
    dsimp [d₁, d₂]; rw [← gcdNorm_mul_reducedGenPoly hl g (t + 1), mul_assoc]
  have hd₁_eq : d₁ * d₁ = (d₀ * d₁) * reducedGenPoly l g t := by
    have hstep1 : d₁ = d₀ * reducedGenPoly l g t := (gcdNorm_mul_reducedGenPoly hl g t).symm
    nth_rw 1 [hstep1]; ring
  rw [hd₂_eq, hd₁_eq] at h3
  exact (mul_dvd_mul_iff_left
    (mul_ne_zero (monic_gcdNorm hl g t).ne_zero (monic_gcdNorm hl g (t + 1)).ne_zero)).mp h3

private lemma gcdNorm_add_dvd_mul_reducedGenPoly_pow {F : Type*} [Field F] [DecidableEq F]
    {l : ℕ} (hl : 0 < l) (g : F[X]) (t k : ℕ) :
    gcdNorm l g (t + k) ∣ gcdNorm l g t * (reducedGenPoly l g t) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : reducedGenPoly l g (t + k) ∣ reducedGenPoly l g t := by
      clear ih
      induction k with
      | zero => exact dvd_rfl
      | succ k ihk => rw [Nat.add_succ]; exact (reducedGenPoly_succ_dvd hl g (t + k)).trans ihk
    rw [Nat.add_succ, ← gcdNorm_mul_reducedGenPoly hl g (t + k), pow_succ]
    exact (mul_dvd_mul ih hle).trans (by rw [mul_assoc])

/-- If `g ∣ (X ^ l - 1) ^ M` (`0 < l`, `t ≤ M`), then
`g ∣ (X ^ l - 1) ^ t * (reducedGenPoly l g t) ^ M`. -/
theorem dvd_X_pow_sub_one_pow_mul_reducedGenPoly_pow {F : Type*} [Field F] [DecidableEq F]
    {l : ℕ} (hl : 0 < l) {g : F[X]} {t M : ℕ} (ht : t ≤ M) (hg : g ∣ (X ^ l - 1) ^ M) :
    g ∣ (X ^ l - 1) ^ t * (reducedGenPoly l g t) ^ M := by
  have hg_norm : g ∣ gcdNorm l g M := dvd_gcdNorm dvd_rfl hg
  have hM : M = t + (M - t) := (Nat.add_sub_cancel' ht).symm
  have hdvd1 : gcdNorm l g M ∣ gcdNorm l g t * (reducedGenPoly l g t) ^ (M - t) := by
    nth_rw 1 [hM]; exact gcdNorm_add_dvd_mul_reducedGenPoly_pow hl g t (M - t)
  have hdvd2 : gcdNorm l g t * (reducedGenPoly l g t) ^ (M - t) ∣
      (X ^ l - 1) ^ t * (reducedGenPoly l g t) ^ M :=
    mul_dvd_mul (gcdNorm_dvd_right l g t) (pow_dvd_pow _ (Nat.sub_le M t))
  exact hg_norm.trans (hdvd1.trans hdvd2)

/-- When `reducedGenPoly l g t = 1`, `reducedCyclicCode l g t = ⊤`. -/
theorem reducedCyclicCode_eq_top_of_eq_one {F : Type*} [Field F] [DecidableEq F] (l : ℕ)
    {g : F[X]} {t : ℕ} (h : reducedGenPoly l g t = 1) : reducedCyclicCode l g t = ⊤ := by
  rw [reducedCyclicCode_def, h, TauCeti.cyclicCodeOfGenPoly_one]

/-- When `0 < l` and `reducedGenPoly l g t = 1`, `reducedCodeDist l g t = 1`. -/
theorem reducedCodeDist_eq_one_of_reducedGenPoly_eq_one {F : Type*} [Field F] [DecidableEq F]
    {l : ℕ} (hl : 0 < l) {g : F[X]} {t : ℕ} (h : reducedGenPoly l g t = 1) :
    reducedCodeDist l g t = 1 := by
  have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  have hne : (1 : F[X]) ≠ X ^ l - 1 := by
    intro heq
    have hdeg := congrArg Polynomial.natDegree heq
    have hdeg_Xl : (X ^ l - 1 : F[X]).natDegree = l := by
      simpa only [C_1] using natDegree_X_pow_sub_C (n := l) (a := (1 : F))
    rw [Polynomial.natDegree_one, hdeg_Xl] at hdeg
    omega
  rw [reducedCodeDist_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (h ▸ hne),
    reducedCyclicCode_eq_top_of_eq_one l h, Submodule.top_coe, Set.hammingMinDist_univ,
    Nat.cast_one]

private lemma isCoprime_pow_sub_min {R : Type*} [CommSemiring R] (p : R) (e m : ℕ) :
    IsCoprime (p ^ (e - min e m)) (p ^ (m - min e m)) := by
  rcases le_total e m with h | h
  · rw [Nat.min_eq_left h, Nat.sub_self, pow_zero]; exact isCoprime_one_left
  · rw [Nat.min_eq_right h, Nat.sub_self, pow_zero]; exact isCoprime_one_right

private lemma normalize_gcd_eq_of_isCoprime {F : Type*} [Field F] [DecidableEq F]
    {P A' B' : F[X]} (hP : P.Monic) (hcop : IsCoprime A' B') :
    normalize (EuclideanDomain.gcd (P * A') (P * B')) = P := by
  obtain ⟨u, v, huv⟩ := hcop
  have hdvd1 : P ∣ normalize (EuclideanDomain.gcd (P * A') (P * B')) :=
    (EuclideanDomain.dvd_gcd (dvd_mul_right P A') (dvd_mul_right P B')).trans
      (associated_normalize _).dvd
  have hdvd2 : normalize (EuclideanDomain.gcd (P * A') (P * B')) ∣ P := by
    have hP_eq : u * (P * A') + v * (P * B') = P := by
      rw [show u * (P * A') + v * (P * B') = P * (u * A' + v * B') by ring, huv, mul_one]
    have hdvd_sum :
        normalize (EuclideanDomain.gcd (P * A') (P * B')) ∣ u * (P * A') + v * (P * B') :=
      (associated_normalize _).symm.dvd.trans
        (dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left (P * A') (P * B')) u)
          (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right (P * A') (P * B')) v))
    rwa [hP_eq] at hdvd_sum
  have hmon_gcd : (normalize (EuclideanDomain.gcd (P * A') (P * B'))).Monic :=
    Polynomial.monic_normalize fun h0 ↦ by
      rw [h0, normalize_zero, zero_dvd_iff] at hdvd2; exact hP.ne_zero hdvd2
  exact Polynomial.eq_of_monic_of_associated hmon_gcd hP (associated_of_dvd_dvd hdvd2 hdvd1)

/-- Coprime two-factor formula for `reducedGenPoly l (A ^ e₁ * B ^ e₂) t` when
`A * B = X ^ l - 1`, `A.Monic`, `B.Monic`, and `IsCoprime A B`. -/
theorem reducedGenPoly_pow_mul_pow_of_mul_eq {F : Type*} [Field F] [DecidableEq F] {l : ℕ}
    (hl : 0 < l) {A B : F[X]} (hA : A.Monic) (hB : B.Monic) (hcop : IsCoprime A B)
    (hAB : A * B = X ^ l - 1) (e₁ e₂ t : ℕ) :
    reducedGenPoly l (A ^ e₁ * B ^ e₂) t =
      (if t < e₁ then A else 1) * (if t < e₂ then B else 1) := by
  set g : F[X] := A ^ e₁ * B ^ e₂
  let P : ℕ → F[X] := fun m ↦ A ^ min e₁ m * B ^ min e₂ m
  have hP_monic : ∀ m, (P m).Monic := fun m ↦ (hA.pow _).mul (hB.pow _)
  have hgcd_eq : ∀ m, gcdNorm l g m = P m := fun m ↦ by
    let A' : F[X] := A ^ (e₁ - min e₁ m) * B ^ (e₂ - min e₂ m)
    let B' : F[X] := A ^ (m - min e₁ m) * B ^ (m - min e₂ m)
    have hsplit : ∀ a₁ a₂ b₁ b₂ : ℕ,
        (A ^ min a₁ b₁ * B ^ min a₂ b₂) * (A ^ (a₁ - min a₁ b₁) * B ^ (a₂ - min a₂ b₂)) =
          A ^ a₁ * B ^ a₂ := fun a₁ a₂ b₁ b₂ ↦ by
      calc
        (A ^ min a₁ b₁ * B ^ min a₂ b₂) * (A ^ (a₁ - min a₁ b₁) * B ^ (a₂ - min a₂ b₂))
          = (A ^ min a₁ b₁ * A ^ (a₁ - min a₁ b₁)) *
              (B ^ min a₂ b₂ * B ^ (a₂ - min a₂ b₂)) := by ring
        _ = A ^ a₁ * B ^ a₂ := by
          rw [← pow_add, ← pow_add, Nat.add_sub_of_le (Nat.min_le_left _ _),
            Nat.add_sub_of_le (Nat.min_le_left _ _)]
    have hg_eq : g = P m * A' := (hsplit e₁ e₂ m m).symm
    have hB_eq : (X ^ l - 1 : F[X]) ^ m = P m * B' := by
      rw [← hAB, mul_pow, ← hsplit m m e₁ e₂]
      simp only [P, B', Nat.min_comm]
    have hcopA : IsCoprime (A ^ (e₁ - min e₁ m)) B' :=
      (isCoprime_pow_sub_min A e₁ m).mul_right (hcop.pow)
    have hcopB : IsCoprime (B ^ (e₂ - min e₂ m)) B' :=
      (hcop.symm.pow).mul_right (isCoprime_pow_sub_min B e₂ m)
    dsimp [gcdNorm]
    rw [hg_eq, hB_eq]
    exact normalize_gcd_eq_of_isCoprime (hP_monic m) (hcopA.mul_left hcopB)
  have hstep : ∀ (q : F[X]) (e : ℕ),
      q ^ min e (t + 1) = q ^ min e t * (if t < e then q else 1) := fun q e ↦ by
    by_cases h : t < e
    · simp only [Nat.min_eq_right h, Nat.min_eq_right h.le, h, ↓reduceIte, pow_succ]
    · have hle : e ≤ t := Nat.not_lt.mp h
      simp only [Nat.min_eq_left (Nat.le_succ_of_le hle), Nat.min_eq_left hle, h, ↓reduceIte,
        mul_one]
  have hmul := gcdNorm_mul_reducedGenPoly hl g t
  rw [hgcd_eq t, hgcd_eq (t + 1)] at hmul
  refine mul_left_cancel₀ (hP_monic t).ne_zero ?_
  rw [hmul]
  dsimp [P]
  rw [hstep A e₁, hstep B e₂]
  ring

/-- For `0 < l` and `g = (X ^ l - 1) ^ a`, `reducedGenPoly l g t = X ^ l - 1` when `t < a`, and
`1` when `a ≤ t`. -/
theorem reducedGenPoly_X_pow_sub_one_pow {F : Type*} [Field F] [DecidableEq F] {l : ℕ}
    (hl : 0 < l) (a t : ℕ) :
    reducedGenPoly l ((X ^ l - 1 : F[X]) ^ a) t = if t < a then X ^ l - 1 else 1 := by
  have h := reducedGenPoly_pow_mul_pow_of_mul_eq (F := F) hl (monic_X_pow_sub_one hl)
    monic_one isCoprime_one_right (mul_one (X ^ l - 1)) a 0 t
  simpa using h

end ReducedGenPoly

section MinimumDistance

private lemma exists_X_pow_sub_one_pow_factorization {F : Type*} [Field F] {l : ℕ} (hl : 0 < l)
    {f : F[X]} (hf0 : f ≠ 0) : ∃ t v, f = (X ^ l - 1) ^ t * v ∧ ¬ (X ^ l - 1 ∣ v) := by
  generalize hn : f.natDegree = n
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases hdvd : X ^ l - 1 ∣ f
    · obtain ⟨f₁, hf₁⟩ := hdvd
      have hf₁0 : f₁ ≠ 0 := fun h ↦ hf0 (by simp [hf₁, h])
      have hXl0 : (X ^ l - 1 : F[X]) ≠ 0 := (monic_X_pow_sub_one hl).ne_zero
      have hdeg_Xl : (X ^ l - 1 : F[X]).natDegree = l := by
        simpa only [C_1] using natDegree_X_pow_sub_C (n := l) (a := (1 : F))
      have hlt : f₁.natDegree < n := by
        rw [← hn, hf₁, natDegree_mul hXl0 hf₁0, hdeg_Xl]; omega
      obtain ⟨t, v, htv, hndvd⟩ := ih f₁.natDegree hlt hf₁0 rfl
      exact ⟨t + 1, v, by rw [hf₁, htv, pow_succ', mul_assoc], hndvd⟩
    · exact ⟨0, f, by simp, hdvd⟩

private lemma card_support_mul_X_pow_modByMonic {F : Type*} [Field F] {N : ℕ} (hN : 0 < N)
    {A : F[X]} (hA : A.degree < (N : WithBot ℕ)) (q : ℕ) :
    ((A * X ^ q) %ₘ (X ^ N - 1)).support.card = A.support.card := by
  classical
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hmon : (X ^ N - 1 : F[X]).Monic := monic_X_pow_sub_one hN
  have hdeg_XN : (X ^ N - 1 : F[X]).degree = (N : WithBot ℕ) := by
    simpa only [C_1] using degree_X_pow_sub_C hN (1 : F)
  induction q with
  | zero =>
    rw [pow_zero, mul_one, (Polynomial.modByMonic_eq_self_iff hmon).mpr (hdeg_XN.symm ▸ hA)]
  | succ q ih =>
    set B := (A * X ^ q) %ₘ (X ^ N - 1)
    have hB_deg : B.degree < (N : WithBot ℕ) := hdeg_XN ▸ Polynomial.degree_modByMonic_lt _ hmon
    have hmod_step : (A * X ^ (q + 1)) %ₘ (X ^ N - 1) = (X * B) %ₘ (X ^ N - 1) := by
      have h1 : A * X ^ (q + 1) = X * B + (X ^ N - 1) * (X * ((A * X ^ q) /ₘ (X ^ N - 1))) := by
        have hdiv := Polynomial.modByMonic_add_div (A * X ^ q) (X ^ N - 1)
        nth_rw 1 [pow_succ]
        rw [show A * (X ^ q * X) = X * (A * X ^ q) by ring]
        nth_rw 1 [← hdiv]
        ring
      have hq0 : ((X ^ N - 1) * (X * ((A * X ^ q) /ₘ (X ^ N - 1)))) %ₘ (X ^ N - 1) = 0 :=
        (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mpr (dvd_mul_right _ _)
      rw [h1, Polynomial.add_modByMonic, hq0, add_zero]
    let vB : Fin N → F := TauCeti.polyToCodeword N B
    have hvB : TauCeti.codewordToPoly vB = B :=
      TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hB_deg
    have hshift := TauCeti.codewordToPoly_cyclicShift vB
    rw [hvB] at hshift
    have hXB_eq : X * B = TauCeti.codewordToPoly (TauCeti.cyclicShift F N vB) +
        (X ^ N - 1) * C (vB ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) := by
      rw [hshift]; ring
    have hXB_mod : (X * B) %ₘ (X ^ N - 1) =
        TauCeti.codewordToPoly (TauCeti.cyclicShift F N vB) := by
      have hq0 : ((X ^ N - 1) * C (vB ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩)) %ₘ (X ^ N - 1) = 0 :=
        (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mpr (dvd_mul_right _ _)
      have hdeg_s : (TauCeti.codewordToPoly (TauCeti.cyclicShift F N vB)).degree <
          (X ^ N - 1 : F[X]).degree :=
        hdeg_XN.symm ▸ TauCeti.degree_codewordToPoly_lt _
      rw [hXB_eq, Polynomial.add_modByMonic, hq0, add_zero,
        (Polynomial.modByMonic_eq_self_iff hmon).mpr hdeg_s]
    have hcard_shift :
        (TauCeti.codewordToPoly (TauCeti.cyclicShift F N vB)).support.card = B.support.card := by
      rw [← hammingNorm_polyToCodeword_eq_card_support (TauCeti.degree_codewordToPoly_lt _),
        TauCeti.polyToCodeword_codewordToPoly, ← hammingNorm_polyToCodeword_eq_card_support hB_deg,
        hammingNorm, hammingNorm]
      refine Finset.card_bij (fun i _ ↦ (TauCeti.cyclicShiftPerm N).symm i) ?_
        (fun _ _ _ _ h ↦ (TauCeti.cyclicShiftPerm N).symm.injective h) ?_
      · intro i hi
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, TauCeti.cyclicShift_apply]
          using hi
      · intro j hj
        refine ⟨TauCeti.cyclicShiftPerm N j, ?_, (TauCeti.cyclicShiftPerm N).symm_apply_apply j⟩
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, TauCeti.cyclicShift_apply,
          Equiv.symm_apply_apply] using hj
    rw [hmod_step, hXB_mod, hcard_shift, ih]

private noncomputable def coprimeMulModEquiv {l N : ℕ} (hl : 0 < l) (hcop : Nat.Coprime l N) :
    Fin l ≃ Fin l :=
  Equiv.ofBijective (fun j : Fin l ↦ ⟨(j.val * N) % l, Nat.mod_lt _ hl⟩) <|
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun j₁ j₂ h ↦ by
      have hmod : (j₁.val * N) % l = (j₂.val * N) % l := congrArg Fin.val h
      have hstep : ∀ {a b : Fin l}, a.val ≤ b.val → (a.val * N) % l = (b.val * N) % l → a = b := by
        intro a b hle hm
        have hdvd_mul : l ∣ (b.val - a.val) * N := by
          rw [Nat.sub_mul]; exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right N hle)).mp hm
        have hdvd : l ∣ b.val - a.val := hcop.dvd_of_dvd_mul_right hdvd_mul
        have hzero : b.val - a.val = 0 :=
          Nat.eq_zero_of_dvd_of_lt hdvd (lt_of_le_of_lt (Nat.sub_le _ _) b.isLt)
        exact Fin.ext (by omega)
      rcases le_total j₁.val j₂.val with hle | hle
      · exact hstep hle hmod
      · exact (hstep hle hmod.symm).symm, rfl⟩

private lemma sum_pow_char_pow {R ι : Type*} [CommSemiring R] (p : ℕ) [CharP R p]
    [hp : Fact p.Prime] (s : Finset ι) (f : ι → R) (e : ℕ) :
    (∑ i ∈ s, f i) ^ (p ^ e) = ∑ i ∈ s, (f i) ^ (p ^ e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero e hp.out.ne_zero)]
  | insert a s ha ih => rw [Finset.sum_insert ha, add_pow_char_pow, ih, Finset.sum_insert ha]

private lemma support_C_mul_eq {F : Type*} [Field F] {c : F} (hc : c ≠ 0) (f : F[X]) :
    (C c * f).support = f.support := by
  classical
  ext k; simp [mem_support_iff, coeff_C_mul, hc]

private lemma exists_codeword_hammingNorm_eq_radixWeightFactor_mul {F : Type*} [Field F]
    [DecidableEq F] (p : ℕ) [CharP F p] [hp : Fact p.Prime] {l e t : ℕ} (hl : 0 < l)
    (hcop : Nat.Coprime l p) {g : F[X]} (hg : g ∣ X ^ (l * p ^ e) - 1) (ht : t < p ^ e)
    {u : Fin l → F} (hu : u ∈ reducedCyclicCode l g t) :
    ∃ c ∈ TauCeti.cyclicCodeOfGenPoly (l * p ^ e) g,
      hammingNorm c = radixWeightFactor p t * hammingNorm u := by
  set N := p ^ e
  have hN_pos : 0 < N := pow_pos hp.out.pos e
  have hcopN : Nat.Coprime l N := hcop.pow_right e
  set U := TauCeti.codewordToPoly u
  set P := (X ^ l - 1) ^ t * U ^ N
  set f := P %ₘ (X ^ (l * N) - 1)
  let c : Fin (l * N) → F := TauCeti.polyToCodeword (l * N) f
  have hmon_lN : (X ^ (l * N) - 1 : F[X]).Monic := monic_X_pow_sub_one (Nat.mul_pos hl hN_pos)
  have hdeg_lN : (X ^ (l * N) - 1 : F[X]).degree = ((l * N : ℕ) : WithBot ℕ) := by
    simpa only [C_1] using degree_X_pow_sub_C (Nat.mul_pos hl hN_pos) (1 : F)
  have hf_deg : f.degree < ((l * N : ℕ) : WithBot ℕ) :=
    hdeg_lN ▸ Polynomial.degree_modByMonic_lt P hmon_lN
  have hc_mem : c ∈ TauCeti.cyclicCodeOfGenPoly (l * N) g :=
    TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hf_deg (by
      have hg_pow : g ∣ (X ^ l - 1) ^ N := by
        have hpow : (X ^ l - 1 : F[X]) ^ N = X ^ (l * N) - 1 := by
          rw [sub_pow_char_pow, one_pow, ← pow_mul]
        rwa [hpow]
      have hg_red : g ∣ (X ^ l - 1) ^ t * (reducedGenPoly l g t) ^ N :=
        dvd_X_pow_sub_one_pow_mul_reducedGenPoly_pow hl ht.le hg_pow
      have hU_dvd : (reducedGenPoly l g t) ^ N ∣ U ^ N :=
        pow_dvd_pow_of_dvd (TauCeti.mem_cyclicCodeOfGenPoly.mp hu) N
      have hg_P : g ∣ P := hg_red.trans (mul_dvd_mul_left _ hU_dvd)
      have hrem : f = P - (X ^ (l * N) - 1) * (P /ₘ (X ^ (l * N) - 1)) :=
        eq_sub_of_add_eq (Polynomial.modByMonic_add_div P (X ^ (l * N) - 1))
      rw [hrem]
      exact dvd_sub hg_P (dvd_mul_of_dvd_left hg _))
  refine ⟨c, hc_mem, ?_⟩
  rw [hammingNorm_polyToCodeword_eq_card_support hf_deg,
    card_support_eq_sum_card_support_stridePoly hl f, ← Fin.sum_univ_eq_sum_range]
  let σ : Fin l ≃ Fin l := coprimeMulModEquiv hl hcopN
  rw [← Equiv.sum_comp σ]
  have hU_pow : U ^ N = ∑ i : Fin l, Polynomial.monomial (i.val * N) ((u i) ^ N) := by
    change (∑ i : Fin l, Polynomial.monomial (i : ℕ) (u i)) ^ (p ^ e) = _
    rw [sum_pow_char_pow p]
    refine Finset.sum_congr rfl fun i _ ↦ by
      rw [← C_mul_X_pow_eq_monomial, mul_pow, ← C_pow, ← pow_mul, C_mul_X_pow_eq_monomial]
  have hterm : ∀ j : Fin l, (stridePoly l (σ j).val f).support.card =
      if u j ≠ 0 then radixWeightFactor p t else 0 := fun j ↦ by
    have hσ_lt : (σ j).val < l := (σ j).isLt
    rw [stridePoly_modByMonic_X_pow_mul hl hN_pos hσ_lt P,
      stridePoly_X_pow_sub_one_pow_mul hl hσ_lt (U ^ N), hU_pow, stridePoly_sum hl]
    have hsum_single : (∑ i : Fin l, stridePoly l (σ j).val
        (Polynomial.monomial (i.val * N) ((u i) ^ N))) = C ((u j) ^ N) * X ^ ((j.val * N) / l) := by
      rw [Finset.sum_eq_single j]
      · rw [stridePoly_monomial hl hσ_lt]
        have hmod : (j.val * N) % l = (σ j).val := rfl
        simp only [hmod, ↓reduceIte, C_mul_X_pow_eq_monomial]
      · intro i _ hij
        rw [stridePoly_monomial hl hσ_lt]
        have hne : (i.val * N) % l ≠ (σ j).val := fun hval ↦ hij (σ.injective (Fin.ext hval))
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    rw [hsum_single]
    have hmul_eq : (X - 1 : F[X]) ^ t * (C ((u j) ^ N) * X ^ ((j.val * N) / l)) =
        C ((u j) ^ N) * ((X - 1) ^ t * X ^ ((j.val * N) / l)) := by ring
    have hmod_C : (C ((u j) ^ N) * ((X - 1) ^ t * X ^ ((j.val * N) / l))) %ₘ (X ^ N - 1) =
        C ((u j) ^ N) * (((X - 1) ^ t * X ^ ((j.val * N) / l)) %ₘ (X ^ N - 1)) := by
      have hmon_N : (X ^ N - 1 : F[X]).Monic := monic_X_pow_sub_one hN_pos
      have hdiv := Polynomial.modByMonic_add_div
        ((X - 1 : F[X]) ^ t * X ^ ((j.val * N) / l)) (X ^ N - 1)
      have h1 : C ((u j) ^ N) * ((X - 1) ^ t * X ^ ((j.val * N) / l)) =
          C ((u j) ^ N) * (((X - 1) ^ t * X ^ ((j.val * N) / l)) %ₘ (X ^ N - 1)) +
            (X ^ N - 1) * (C ((u j) ^ N) *
              (((X - 1) ^ t * X ^ ((j.val * N) / l)) /ₘ (X ^ N - 1))) := by
        conv_lhs => rw [← hdiv]
        ring
      have hq0 : ((X ^ N - 1) * (C ((u j) ^ N) *
          (((X - 1) ^ t * X ^ ((j.val * N) / l)) /ₘ (X ^ N - 1)))) %ₘ (X ^ N - 1) = 0 :=
        (Polynomial.modByMonic_eq_zero_iff_dvd hmon_N).mpr (dvd_mul_right _ _)
      have hdeg_C :
          (C ((u j) ^ N) * (((X - 1) ^ t * X ^ ((j.val * N) / l)) %ₘ (X ^ N - 1))).degree <
            (X ^ N - 1 : F[X]).degree := by
        calc
          (C ((u j) ^ N) * (((X - 1) ^ t * X ^ ((j.val * N) / l)) %ₘ (X ^ N - 1))).degree
            ≤ (C ((u j) ^ N)).degree +
                (((X - 1) ^ t * X ^ ((j.val * N) / l)) %ₘ (X ^ N - 1)).degree :=
              Polynomial.degree_mul_le _ _
          _ ≤ 0 + (((X - 1) ^ t * X ^ ((j.val * N) / l)) %ₘ (X ^ N - 1)).degree :=
              add_le_add_left Polynomial.degree_C_le _
          _ < (X ^ N - 1 : F[X]).degree := by
              rw [zero_add]; exact Polynomial.degree_modByMonic_lt _ hmon_N
      rw [h1, Polynomial.add_modByMonic, hq0, add_zero,
        (Polynomial.modByMonic_eq_self_iff hmon_N).mpr hdeg_C]
    rw [hmul_eq, hmod_C]
    by_cases huj : u j = 0
    · simp [huj, zero_pow (Nat.ne_of_gt hN_pos)]
    · have hpow_ne : (u j) ^ N ≠ 0 := pow_ne_zero N huj
      have hdeg_X1t : ((X - 1 : F[X]) ^ t).degree < (N : WithBot ℕ) := by
        have hmon : (X - 1 : F[X]).Monic := by simpa only [C_1] using monic_X_sub_C (1 : F)
        have hdeg1 : (X - 1 : F[X]).natDegree = 1 := by
          simpa only [C_1] using natDegree_X_sub_C (1 : F)
        rw [Polynomial.degree_eq_natDegree (hmon.pow t).ne_zero, hmon.natDegree_pow, hdeg1,
          mul_one]
        exact WithBot.coe_lt_coe.mpr ht
      split_ifs with hne
      · rw [support_C_mul_eq hpow_ne, card_support_mul_X_pow_modByMonic hN_pos hdeg_X1t,
          card_support_X_sub_one_pow_eq_radixWeightFactor p t]
      · exact absurd huj hne
  simp only [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm, hammingNorm]

private lemma hammingNorm_sub_eq_hammingDist {R ι : Type*} [Ring R] [DecidableEq R] [Fintype ι]
    (x y : ι → R) : hammingNorm (x - y) = hammingDist x y := by
  simp only [hammingNorm, hammingDist, Pi.sub_apply, sub_ne_zero]

/-- **Minimum-weight codeword factorization**: for `c ∈ C` of weight `d_H(C)` with
`c = (X^l - 1)^t * v` (`t < p^e`, `¬ (X^l - 1 ∣ v)`), `w_H(c) = P_t * w_H(v %ₘ (X^l - 1))`, and
if `w_H(v %ₘ (X^l - 1)) = 1`, the support of `c` lies in a single residue class modulo `l`. -/
theorem repeatedRootCyclicCode_minWeight_factorization {F : Type*} [Field F] [DecidableEq F]
    (p : ℕ) [CharP F p] [Fact p.Prime] {l e t : ℕ} (hl : 0 < l) (hcop : Nat.Coprime l p)
    {g : F[X]} (hg : g ∣ X ^ (l * p ^ e) - 1) {c : Fin (l * p ^ e) → F}
    (hc_mem : c ∈ TauCeti.cyclicCodeOfGenPoly (l * p ^ e) g)
    (hc_min : hammingNorm c =
      (TauCeti.cyclicCodeOfGenPoly (l * p ^ e) g : Set (Fin (l * p ^ e) → F)).hammingMinDist)
    (ht : t < p ^ e) {v : F[X]} (hfac : TauCeti.codewordToPoly c = (X ^ l - 1) ^ t * v)
    (hndvd : ¬ (X ^ l - 1 ∣ v)) :
    hammingNorm c =
        radixWeightFactor p t * hammingNorm (TauCeti.polyToCodeword l (v %ₘ (X ^ l - 1))) ∧
      (hammingNorm (TauCeti.polyToCodeword l (v %ₘ (X ^ l - 1))) = 1 →
        ∃ j₀ < l, ∀ i : Fin (l * p ^ e), c i ≠ 0 → i.val % l = j₀) := by
  set u : Fin l → F := TauCeti.polyToCodeword l (v %ₘ (X ^ l - 1))
  have hmon_Xl : (X ^ l - 1 : F[X]).Monic := monic_X_pow_sub_one hl
  have hdeg_Xl : (X ^ l - 1 : F[X]).degree = (l : WithBot ℕ) := by
    simpa only [C_1] using degree_X_pow_sub_C hl (1 : F)
  have hrem_deg : (v %ₘ (X ^ l - 1)).degree < (l : WithBot ℕ) :=
    hdeg_Xl ▸ Polynomial.degree_modByMonic_lt v hmon_Xl
  have hu_poly : TauCeti.codewordToPoly u = v %ₘ (X ^ l - 1) :=
    TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hrem_deg
  have hu_mem : u ∈ reducedCyclicCode l g t := by
    rw [reducedCyclicCode_def, TauCeti.mem_cyclicCodeOfGenPoly, hu_poly]
    have hgv : g ∣ (X ^ l - 1) ^ t * v := hfac ▸ TauCeti.mem_cyclicCodeOfGenPoly.mp hc_mem
    exact reducedGenPoly_dvd_modByMonic_of_dvd_X_pow_sub_one_pow_mul hl hgv
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hrem0 : v %ₘ (X ^ l - 1) = 0 := by rw [← hu_poly, hu0, map_zero]
    exact hndvd ((Polynomial.modByMonic_eq_zero_iff_dvd hmon_Xl).mp hrem0)
  have hlb : radixWeightFactor p t * hammingNorm u ≤ hammingNorm c :=
    radixWeightFactor_mul_le_hammingNorm_of_X_pow_sub_one_pow_mul p hl hfac
  obtain ⟨c', hc'_mem, hc'_wt⟩ := exists_codeword_hammingNorm_eq_radixWeightFactor_mul p hl hcop
    hg ht hu_mem
  have hc'_ne : c' ≠ 0 := by
    intro h0
    rw [h0, hammingNorm_zero] at hc'_wt
    have hpos : 0 < radixWeightFactor p t * hammingNorm u :=
      Nat.mul_pos (radixWeightFactor_pos p t) (hammingNorm_pos_iff.mpr hu_ne)
    omega
  have hub : hammingNorm c ≤ radixWeightFactor p t * hammingNorm u := by
    rw [hc_min, ← hc'_wt]
    have hdist :
        (TauCeti.cyclicCodeOfGenPoly (l * p ^ e) g :
          Set (Fin (l * p ^ e) → F)).hammingMinDist ≤ hammingDist c' 0 :=
      Set.hammingMinDist_le hc'_mem (zero_mem _) hc'_ne
    rwa [hammingDist_zero_right] at hdist
  have hwt_eq : hammingNorm c = radixWeightFactor p t * hammingNorm u := le_antisymm hub hlb
  refine ⟨hwt_eq, fun hu1 ↦ ?_⟩
  have hsupp_card : (v %ₘ (X ^ l - 1)).support.card = 1 := by
    rwa [← hammingNorm_polyToCodeword_eq_card_support hrem_deg]
  obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hsupp_card
  have hj₀_mem : j₀ ∈ (v %ₘ (X ^ l - 1)).support := by
    rw [hj₀_eq]; exact Finset.mem_singleton_self j₀
  have hj₀_lt : j₀ < l := by
    by_contra hge
    exact (mem_support_iff.mp hj₀_mem)
      (Polynomial.coeff_eq_zero_of_degree_lt
        (hrem_deg.trans_le (Nat.cast_le.mpr (Nat.not_lt.mp hge))))
  have hj₀_bound : radixWeightFactor p t ≤
      (stridePoly l j₀ (TauCeti.codewordToPoly c)).support.card := by
    rw [hfac, stridePoly_X_pow_sub_one_pow_mul hl hj₀_lt]
    refine radixWeightFactor_le_card_support_of_X_sub_one_pow_mul p t ?_
    rw [← C_1, dvd_iff_isRoot, IsRoot.def, eval_one_stridePoly_eq_coeff_modByMonic hl hj₀_lt]
    exact mem_support_iff.mp hj₀_mem
  have hsum_str :
      ∑ j ∈ Finset.range l, (stridePoly l j (TauCeti.codewordToPoly c)).support.card =
        radixWeightFactor p t := by
    rw [← card_support_eq_sum_card_support_stridePoly hl,
      ← hammingNorm_polyToCodeword_eq_card_support (TauCeti.degree_codewordToPoly_lt c),
      TauCeti.polyToCodeword_codewordToPoly, hwt_eq, hu1, mul_one]
  refine ⟨j₀, hj₀_lt, fun i hi ↦ ?_⟩
  by_contra hne
  have hi_mod_lt : i.val % l < l := Nat.mod_lt i.val hl
  have hpair_sub : ({j₀, i.val % l} : Finset ℕ) ⊆ Finset.range l := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by assumption)
  have hsum_le := Finset.sum_le_sum_of_subset hpair_sub
    (f := fun j ↦ (stridePoly l j (TauCeti.codewordToPoly c)).support.card)
  rw [Finset.sum_pair (Ne.symm hne), hsum_str] at hsum_le
  have hi_pos : 0 < (stridePoly l (i.val % l) (TauCeti.codewordToPoly c)).support.card := by
    refine Finset.card_pos.mpr ⟨i.val / l, mem_support_iff.mpr ?_⟩
    rw [coeff_stridePoly hl]
    have hdiv := Nat.div_add_mod i.val l
    rw [mul_comm] at hdiv
    rwa [hdiv, TauCeti.coeff_codewordToPoly]
  omega

/-- **Minimum Hamming distance of repeated-root cyclic codes**: for nonzero
`C = cyclicCodeOfGenPoly (l * p^e) g`,
`d_H(C) = min_{0 ≤ t < p^e} P_t * d(C̄_t)` in `WithTop ℕ`. -/
theorem repeatedRootCyclicCode_hammingMinDist {F : Type*} [Field F] [DecidableEq F] (p : ℕ)
    [CharP F p] [hp : Fact p.Prime] {l e : ℕ} (hl : 0 < l) (hcop : Nat.Coprime l p) {g : F[X]}
    (hg : g ∣ X ^ (l * p ^ e) - 1) (hC : TauCeti.cyclicCodeOfGenPoly (l * p ^ e) g ≠ ⊥) :
    ((TauCeti.cyclicCodeOfGenPoly (l * p ^ e) g :
        Set (Fin (l * p ^ e) → F)).hammingMinDist : WithTop ℕ) =
      (Finset.range (p ^ e)).inf' (Finset.nonempty_range_iff.mpr (pow_ne_zero e hp.out.ne_zero))
        (fun t ↦ (radixWeightFactor p t : WithTop ℕ) * reducedCodeDist l g t) := by
  set C := TauCeti.cyclicCodeOfGenPoly (l * p ^ e) g
  have hN_pos : 0 < p ^ e := pow_pos hp.out.pos e
  have hC_nontriv : (C : Set (Fin (l * p ^ e) → F)).Nontrivial := by
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
    exact ⟨c, hc, 0, zero_mem C, hc0⟩
  obtain ⟨x, hx, y, hy, hxy, hdist_eq⟩ := Set.exists_hammingDist_eq_hammingMinDist hC_nontriv
  let c₀ : Fin (l * p ^ e) → F := x - y
  have hc₀_mem : c₀ ∈ C := sub_mem hx hy
  have hc₀_ne : c₀ ≠ 0 := sub_ne_zero.mpr hxy
  have hc₀_wt : hammingNorm c₀ = (C : Set (Fin (l * p ^ e) → F)).hammingMinDist := by
    rw [hammingNorm_sub_eq_hammingDist, hdist_eq]
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro t ht_mem
    have ht : t < p ^ e := Finset.mem_range.mp ht_mem
    rw [reducedCodeDist_def]
    split_ifs with hgen
    · exact le_of_le_of_eq le_top
        (WithTop.mul_top (by exact_mod_cast (radixWeightFactor_pos p t).ne')).symm
    · have hred_ne_bot : reducedCyclicCode l g t ≠ ⊥ := by
        intro hbot; apply hgen
        have hmon := monic_reducedGenPoly hl g t
        have hdvd := reducedGenPoly_dvd_X_pow_sub_one hl g t
        have : NeZero l := ⟨Nat.ne_of_gt hl⟩
        have hdeg_le := TauCeti.natDegree_le_of_dvd_X_pow_sub_one hdvd
        have hfin0 := Submodule.finrank_eq_zero.mpr hbot
        rw [reducedCyclicCode_def, TauCeti.finrank_cyclicCodeOfGenPoly hdvd] at hfin0
        have hdeg_eq : (reducedGenPoly l g t).natDegree = l := by omega
        obtain ⟨q, hq⟩ := hdvd
        have hq0 : q ≠ 0 := fun h0 ↦
          (monic_X_pow_sub_one (F := F) hl).ne_zero (by rw [hq, h0, mul_zero])
        have hq_deg : q.natDegree = 0 := by
          have hdeg_Xl : (X ^ l - 1 : F[X]).natDegree = l := by
            simpa only [C_1] using natDegree_X_pow_sub_C (n := l) (a := (1 : F))
          have hmul_deg := Polynomial.natDegree_mul hmon.ne_zero hq0
          rw [← hq, hdeg_Xl, hdeg_eq] at hmul_deg
          omega
        have hq_monic : q.Monic := hmon.of_mul_monic_left (hq ▸ monic_X_pow_sub_one hl)
        have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg
        rw [hq, hq1, mul_one]
      have hred_nontriv : (reducedCyclicCode l g t : Set (Fin l → F)).Nontrivial := by
        obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hred_ne_bot
        exact ⟨u, hu, 0, zero_mem _, hu0⟩
      obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂, hred_dist⟩ :=
        Set.exists_hammingDist_eq_hammingMinDist hred_nontriv
      let u : Fin l → F := u₁ - u₂
      have hu_mem : u ∈ reducedCyclicCode l g t := sub_mem hu₁ hu₂
      have hu_ne : u ≠ 0 := sub_ne_zero.mpr hu₁₂
      have hu_wt : hammingNorm u = (reducedCyclicCode l g t : Set (Fin l → F)).hammingMinDist := by
        rw [hammingNorm_sub_eq_hammingDist, hred_dist]
      obtain ⟨c, hc_mem, hc_wt⟩ :=
        exists_codeword_hammingNorm_eq_radixWeightFactor_mul p hl hcop hg ht hu_mem
      have hc_ne : c ≠ 0 := by
        intro h0
        rw [h0, hammingNorm_zero] at hc_wt
        have hpos : 0 < radixWeightFactor p t * hammingNorm u :=
          Nat.mul_pos (radixWeightFactor_pos p t) (hammingNorm_pos_iff.mpr hu_ne)
        omega
      have hle : (C : Set (Fin (l * p ^ e) → F)).hammingMinDist ≤
          radixWeightFactor p t * (reducedCyclicCode l g t : Set (Fin l → F)).hammingMinDist := by
        rw [← hu_wt, ← hc_wt, ← hammingDist_zero_right c]
        exact Set.hammingMinDist_le hc_mem (zero_mem C) hc_ne
      exact_mod_cast hle
  · have hpoly_ne : TauCeti.codewordToPoly c₀ ≠ 0 :=
      fun h0 ↦ hc₀_ne (TauCeti.codewordToPoly_injective (by simp [h0]))
    obtain ⟨t, v, hfac, hndvd⟩ := exists_X_pow_sub_one_pow_factorization hl hpoly_ne
    have ht_lt : t < p ^ e := by
      have hv0 : v ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero _)
      have hXl0 : (X ^ l - 1 : F[X]) ^ t ≠ 0 := ((monic_X_pow_sub_one hl).pow t).ne_zero
      have hdeg_Xl : ((X ^ l - 1 : F[X]) ^ t).natDegree = t * l := by
        rw [(monic_X_pow_sub_one hl).natDegree_pow]
        have : (X ^ l - 1 : F[X]).natDegree = l := by
          simpa only [C_1] using natDegree_X_pow_sub_C (n := l) (a := (1 : F))
        rw [this]
      have hdeg_c₀ : (TauCeti.codewordToPoly c₀).natDegree < l * p ^ e := by
        have : NeZero (l * p ^ e) := ⟨Nat.ne_of_gt (Nat.mul_pos hl hN_pos)⟩
        exact TauCeti.natDegree_codewordToPoly_lt c₀
      rw [hfac, Polynomial.natDegree_mul hXl0 hv0, hdeg_Xl] at hdeg_c₀
      have htl : t * l < p ^ e * l := by rw [mul_comm (p ^ e) l]; omega
      exact Nat.lt_of_mul_lt_mul_right htl
    have hmin_fac := (repeatedRootCyclicCode_minWeight_factorization p hl hcop hg hc₀_mem hc₀_wt
      ht_lt hfac hndvd).1
    set u : Fin l → F := TauCeti.polyToCodeword l (v %ₘ (X ^ l - 1))
    have hrem_deg : (v %ₘ (X ^ l - 1)).degree < (l : WithBot ℕ) := by
      have hdeg_Xl : (X ^ l - 1 : F[X]).degree = (l : WithBot ℕ) := by
        simpa only [C_1] using degree_X_pow_sub_C hl (1 : F)
      rw [← hdeg_Xl]; exact Polynomial.degree_modByMonic_lt v (monic_X_pow_sub_one hl)
    have hu_poly : TauCeti.codewordToPoly u = v %ₘ (X ^ l - 1) :=
      TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hrem_deg
    have hu_mem : u ∈ reducedCyclicCode l g t := by
      rw [reducedCyclicCode_def, TauCeti.mem_cyclicCodeOfGenPoly, hu_poly]
      exact reducedGenPoly_dvd_modByMonic_of_dvd_X_pow_sub_one_pow_mul hl
        (hfac ▸ TauCeti.mem_cyclicCodeOfGenPoly.mp hc₀_mem)
    have hu_ne : u ≠ 0 := fun hu0 ↦ hndvd
      ((Polynomial.modByMonic_eq_zero_iff_dvd (monic_X_pow_sub_one hl)).mp
        (by rw [← hu_poly, hu0, map_zero]))
    have hgen_ne : reducedGenPoly l g t ≠ X ^ l - 1 := by
      intro hgen
      have : NeZero l := ⟨Nat.ne_of_gt hl⟩
      have hbot : reducedCyclicCode l g t = ⊥ := by
        rw [reducedCyclicCode_def, hgen, TauCeti.cyclicCodeOfGenPoly_X_pow_sub_one]
      rw [hbot, Submodule.mem_bot] at hu_mem
      exact hu_ne hu_mem
    have hred_le : (reducedCyclicCode l g t : Set (Fin l → F)).hammingMinDist ≤ hammingNorm u := by
      rw [← hammingDist_zero_right u]; exact Set.hammingMinDist_le hu_mem (zero_mem _) hu_ne
    refine le_trans (Finset.inf'_le _ (Finset.mem_range.mpr ht_lt)) ?_
    rw [reducedCodeDist_def, ite_eq_right_iff.mpr fun h ↦ absurd h hgen_ne, ← hc₀_wt, hmin_fac]
    exact_mod_cast Nat.mul_le_mul_left (radixWeightFactor p t) hred_le

end MinimumDistance

section Witnesses

/-- Concrete non-vacuity witness over `ZMod 2` of length `4 = 1 * 2^2`: the repeated-root cyclic
code generated by `g = (X - 1)^2` has dimension `2` and minimum Hamming distance `2` via
`repeatedRootCyclicCode_hammingMinDist`. -/
theorem repeatedRootCyclicCode_witness_len_four_zmod_two :
    let g : (ZMod 2)[X] := (X - 1) ^ 2
    let C := TauCeti.cyclicCodeOfGenPoly (1 * 2 ^ 2) g
    IsRepeatedRootConstacyclicCode 2 (1 : (ZMod 2)ˣ) C ∧
      Module.finrank (ZMod 2) C = 2 ∧
      (C : Set (Fin (1 * 2 ^ 2) → ZMod 2)).hammingMinDist = 2 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  intro g codeC
  have hg : g ∣ X ^ (1 * 2 ^ 2) - 1 := by
    refine ⟨(X - 1) ^ 2, ?_⟩
    have hpow : (X ^ 1 - 1 : (ZMod 2)[X]) ^ 4 = X ^ (1 * 2 ^ 2) - 1 := by
      rw [pow_one, one_mul, show (4 : ℕ) = 2 ^ 2 by decide, sub_pow_char_pow, one_pow]
    rw [← hpow]
    dsimp [g]
    ring
  have hcyc : TauCeti.IsCyclicCode codeC := TauCeti.isCyclicCode_cyclicCodeOfGenPoly hg
  have hrep : IsRepeatedRootConstacyclicCode 2 (1 : (ZMod 2)ˣ) codeC := by
    rw [isRepeatedRootConstacyclicCode_iff, TauCeti.isConstacyclicCode_one_iff_isCyclicCode]
    exact ⟨hcyc, by decide⟩
  have hdeg : g.natDegree = 2 := by
    have hm : (X - 1 : (ZMod 2)[X]).Monic := by simpa only [C_1] using monic_X_sub_C (1 : ZMod 2)
    have hd : (X - 1 : (ZMod 2)[X]).natDegree = 1 := by
      simpa only [C_1] using natDegree_X_sub_C (1 : ZMod 2)
    dsimp [g]; rw [hm.natDegree_pow, hd]
  have hfin : Module.finrank (ZMod 2) codeC = 2 := by
    rw [TauCeti.finrank_cyclicCodeOfGenPoly hg, hdeg]; decide
  have hne : codeC ≠ ⊥ := fun hbot ↦ by
    have h0 := Submodule.finrank_eq_zero.mpr hbot; omega
  have hdist_eq := repeatedRootCyclicCode_hammingMinDist (F := ZMod 2) 2 (l := 1) (e := 2)
    (by decide) (by decide) hg hne
  have hg_eq : g = (X ^ 1 - 1 : (ZMod 2)[X]) ^ 2 := by dsimp [g]; rw [pow_one]
  have hr0 : reducedCodeDist 1 g 0 = ⊤ := by
    rw [reducedCodeDist_def, hg_eq, reducedGenPoly_X_pow_sub_one_pow (by decide) 2 0]; simp
  have hr1 : reducedCodeDist 1 g 1 = ⊤ := by
    rw [reducedCodeDist_def, hg_eq, reducedGenPoly_X_pow_sub_one_pow (by decide) 2 1]; simp
  have hr2 : reducedCodeDist 1 g 2 = 1 := by
    refine reducedCodeDist_eq_one_of_reducedGenPoly_eq_one (by decide) ?_
    rw [hg_eq, reducedGenPoly_X_pow_sub_one_pow (by decide) 2 2]; simp
  have hr3 : reducedCodeDist 1 g 3 = 1 := by
    refine reducedCodeDist_eq_one_of_reducedGenPoly_eq_one (by decide) ?_
    rw [hg_eq, reducedGenPoly_X_pow_sub_one_pow (by decide) 2 3]; simp
  have hp2 : radixWeightFactor 2 2 = 2 := by
    rw [radixWeightFactor_eq_mod_add_one_mul_div (by decide : 2 ≤ 2),
      radixWeightFactor_of_lt (by decide : 2 ≤ 2) (by decide : 2 / 2 < 2)]
  have hp3 : radixWeightFactor 2 3 = 4 := by
    rw [radixWeightFactor_eq_mod_add_one_mul_div (by decide : 2 ≤ 2),
      radixWeightFactor_of_lt (by decide : 2 ≤ 2) (by decide : 3 / 2 < 2)]
  have hinf : (Finset.range (2 ^ 2)).inf'
      (Finset.nonempty_range_iff.mpr (pow_ne_zero 2 (by decide)))
      (fun t ↦ (radixWeightFactor 2 t : WithTop ℕ) * reducedCodeDist 1 g t) =
      ((2 : ℕ) : WithTop ℕ) := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun t ht ↦ ?_)
    · refine (Finset.inf'_le _ (Finset.mem_range.mpr (by decide : 2 < 2 ^ 2))).trans ?_
      rw [hp2, hr2]; rfl
    · have ht4 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by
        have := Finset.mem_range.mp ht; omega
      rcases ht4 with rfl | rfl | rfl | rfl
      · rw [hr0, WithTop.mul_top (Nat.cast_ne_zero.mpr (radixWeightFactor_pos 2 0).ne')]
        exact le_top
      · rw [hr1, WithTop.mul_top (Nat.cast_ne_zero.mpr (radixWeightFactor_pos 2 1).ne')]
        exact le_top
      · rw [hp2, hr2]; decide
      · rw [hp3, hr3]; decide
  rw [hinf, Nat.cast_inj] at hdist_eq
  exact ⟨hrep, hfin, hdist_eq⟩

/-- Concrete non-vacuity witness over `ZMod 2` of length `12 = 3 * 2^2`: the repeated-root cyclic
code generated by `g = (X - 1)^3 * (X^2 + X + 1)^2` has dimension `5` and minimum Hamming
distance `4` via `repeatedRootCyclicCode_hammingMinDist`. -/
theorem repeatedRootCyclicCode_witness_len_twelve_zmod_two :
    let g : (ZMod 2)[X] := (X - 1) ^ 3 * (X ^ 2 + X + 1) ^ 2
    let C := TauCeti.cyclicCodeOfGenPoly (3 * 2 ^ 2) g
    IsRepeatedRootConstacyclicCode 2 (1 : (ZMod 2)ˣ) C ∧
      Module.finrank (ZMod 2) C = 5 ∧
      (C : Set (Fin (3 * 2 ^ 2) → ZMod 2)).hammingMinDist = 4 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  intro g codeC
  have hm1 : (X - 1 : (ZMod 2)[X]).Monic := by simpa only [C_1] using monic_X_sub_C (1 : ZMod 2)
  have hm2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).Monic := by
    have heq : (X ^ 2 + X + 1 : (ZMod 2)[X]) = (X + 1) + X ^ 2 := by ring
    rw [heq, Polynomial.Monic, Polynomial.leadingCoeff_add_of_degree_lt]
    · exact Polynomial.leadingCoeff_X_pow 2
    · refine lt_of_le_of_lt (Polynomial.degree_add_le X 1) (max_lt ?_ ?_)
      · rw [Polynomial.degree_X, Polynomial.degree_X_pow]; exact_mod_cast (by decide : 1 < 2)
      · rw [Polynomial.degree_one, Polynomial.degree_X_pow]; exact_mod_cast (by decide : 0 < 2)
  have hAB : (X - 1 : (ZMod 2)[X]) * (X ^ 2 + X + 1) = X ^ 3 - 1 := by ring
  have hcop : IsCoprime (X - 1 : (ZMod 2)[X]) (X ^ 2 + X + 1) := by
    refine ⟨X, 1, ?_⟩
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero (ZMod 2)[X] 2
    calc
      X * (X - 1 : (ZMod 2)[X]) + 1 * (X ^ 2 + X + 1) = 2 * X ^ 2 + 1 := by ring
      _ = 1 := by rw [h2, zero_mul, zero_add]
  have hg : g ∣ X ^ (3 * 2 ^ 2) - 1 := by
    have hpow : (X ^ 3 - 1 : (ZMod 2)[X]) ^ (2 ^ 2) = X ^ (3 * 2 ^ 2) - 1 := by
      rw [sub_pow_char_pow, one_pow, ← pow_mul]
    rw [← hpow, ← hAB, mul_pow]
    exact mul_dvd_mul (pow_dvd_pow _ (by decide : 3 ≤ 2 ^ 2))
      (pow_dvd_pow _ (by decide : 2 ≤ 2 ^ 2))
  have hcyc : TauCeti.IsCyclicCode codeC := TauCeti.isCyclicCode_cyclicCodeOfGenPoly hg
  have hrep : IsRepeatedRootConstacyclicCode 2 (1 : (ZMod 2)ˣ) codeC := by
    rw [isRepeatedRootConstacyclicCode_iff, TauCeti.isConstacyclicCode_one_iff_isCyclicCode]
    exact ⟨hcyc, by decide⟩
  have hdeg2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow 2
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; decide
    · rw [Polynomial.natDegree_one, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · rw [Polynomial.natDegree_X_pow]; decide
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; decide
  have hdeg_g : g.natDegree = 7 := by
    have hd1 : (X - 1 : (ZMod 2)[X]).natDegree = 1 := by
      simpa only [C_1] using natDegree_X_sub_C (1 : ZMod 2)
    dsimp [g]
    rw [(hm1.pow 3).natDegree_mul (hm2.pow 2), hm1.natDegree_pow, hm2.natDegree_pow, hd1, hdeg2]
  have hfin : Module.finrank (ZMod 2) codeC = 5 := by
    rw [TauCeti.finrank_cyclicCodeOfGenPoly hg, hdeg_g]; decide
  have hne : codeC ≠ ⊥ := fun hbot ↦ by
    have h0 := Submodule.finrank_eq_zero.mpr hbot; omega
  have hdist_eq := repeatedRootCyclicCode_hammingMinDist (F := ZMod 2) 2 (l := 3) (e := 2)
    (by decide) (by decide) hg hne
  have hred0 : reducedGenPoly 3 g 0 = X ^ 3 - 1 := by
    dsimp [g]
    rw [reducedGenPoly_pow_mul_pow_of_mul_eq (by decide) hm1 hm2 hcop hAB 3 2 0]
    simpa only [Nat.zero_lt_succ, ↓reduceIte] using hAB
  have hred1 : reducedGenPoly 3 g 1 = X ^ 3 - 1 := by
    dsimp [g]
    rw [reducedGenPoly_pow_mul_pow_of_mul_eq (by decide) hm1 hm2 hcop hAB 3 2 1]
    simpa only [Nat.one_lt_ofNat, ↓reduceIte] using hAB
  have hred2 : reducedGenPoly 3 g 2 = X - 1 := by
    dsimp [g]
    rw [reducedGenPoly_pow_mul_pow_of_mul_eq (by decide) hm1 hm2 hcop hAB 3 2 2]
    simp
  have hred3 : reducedGenPoly 3 g 3 = 1 := by
    dsimp [g]
    rw [reducedGenPoly_pow_mul_pow_of_mul_eq (by decide) hm1 hm2 hcop hAB 3 2 3]
    simp
  have hr0 : reducedCodeDist 3 g 0 = ⊤ := by rw [reducedCodeDist_def, hred0]; simp
  have hr1 : reducedCodeDist 3 g 1 = ⊤ := by rw [reducedCodeDist_def, hred1]; simp
  have hr2 : reducedCodeDist 3 g 2 = 2 := by
    have hne_spc : (X - 1 : (ZMod 2)[X]) ≠ X ^ 3 - 1 := by
      intro heq
      have hdeg := congrArg Polynomial.natDegree heq
      have hd1 : (X - 1 : (ZMod 2)[X]).natDegree = 1 := by
        simpa only [C_1] using natDegree_X_sub_C (1 : ZMod 2)
      have hd3 : (X ^ 3 - 1 : (ZMod 2)[X]).natDegree = 3 := by
        simpa only [C_1] using natDegree_X_pow_sub_C (n := 3) (a := (1 : ZMod 2))
      rw [hd1, hd3] at hdeg
      omega
    have hcode_spc : reducedCyclicCode 3 g 2 = TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) := by
      rw [reducedCyclicCode_def, hred2, TauCeti.cyclicCodeOfGenPoly_X_sub_one]
    have hdist_spc : (reducedCyclicCode 3 g 2 : Set (Fin 3 → ZMod 2)).hammingMinDist = 2 := by
      rw [hcode_spc]
      exact TauCeti.hammingMinDist_singleParityCheckCode (by decide : 2 ≤ Fintype.card (Fin 3))
    rw [reducedCodeDist_def, ite_eq_right_iff.mpr fun h ↦ absurd (hred2 ▸ h) hne_spc, hdist_spc]
    rfl
  have hr3 : reducedCodeDist 3 g 3 = 1 :=
    reducedCodeDist_eq_one_of_reducedGenPoly_eq_one (by decide) hred3
  have hp2 : radixWeightFactor 2 2 = 2 := by
    rw [radixWeightFactor_eq_mod_add_one_mul_div (by decide : 2 ≤ 2),
      radixWeightFactor_of_lt (by decide : 2 ≤ 2) (by decide : 2 / 2 < 2)]
  have hp3 : radixWeightFactor 2 3 = 4 := by
    rw [radixWeightFactor_eq_mod_add_one_mul_div (by decide : 2 ≤ 2),
      radixWeightFactor_of_lt (by decide : 2 ≤ 2) (by decide : 3 / 2 < 2)]
  have hinf : (Finset.range (2 ^ 2)).inf'
      (Finset.nonempty_range_iff.mpr (pow_ne_zero 2 (by decide)))
      (fun t ↦ (radixWeightFactor 2 t : WithTop ℕ) * reducedCodeDist 3 g t) =
      ((4 : ℕ) : WithTop ℕ) := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun t ht ↦ ?_)
    · refine (Finset.inf'_le _ (Finset.mem_range.mpr (by decide : 2 < 2 ^ 2))).trans ?_
      rw [hp2, hr2]; rfl
    · have ht4 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by
        have := Finset.mem_range.mp ht; omega
      rcases ht4 with rfl | rfl | rfl | rfl
      · rw [hr0, WithTop.mul_top (Nat.cast_ne_zero.mpr (radixWeightFactor_pos 2 0).ne')]
        exact le_top
      · rw [hr1, WithTop.mul_top (Nat.cast_ne_zero.mpr (radixWeightFactor_pos 2 1).ne')]
        exact le_top
      · rw [hp2, hr2]; decide
      · rw [hp3, hr3]; decide
  rw [hinf, Nat.cast_inj] at hdist_eq
  exact ⟨hrep, hfin, hdist_eq⟩

end Witnesses

end InformationTheory
