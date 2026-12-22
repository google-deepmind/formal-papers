module

public import PaperLib.Computability.ComputableAnalysis.CauchyReal
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Computable Banach Spaces, Rational Combinations, and Cauchy Representations

This module defines the foundational algebraic and representational infrastructure for Type-2
Effectivity on separable real Banach spaces, building on
`PaperLib.Computability.ComputableAnalysis.CauchyReal`:

- Formal rational linear combination evaluation `evalRatComb` on `List ℚ` over real modules,
  preserving `ratCombAdd`, `ratCombSMul`, `ratCombNeg`, `ratCombSub`, and `ratCombBasis`, together
  with the rational linear span `ratLinearSpan` and its identification with
  `Submodule.span ℚ (Set.range e)` under restriction of scalars.
- The canonical numbering `ratCombSeq` decoding `m : ℕ` via `Denumerable.ofNat (List ℚ) m`,
  accompanied by total computable index combinators `codeAdd`, `codeSMul`, `codeNeg`, `codeSub`,
  `codeBasis`, and `codeZero`.
- Effective generating sequences `IsEffectiveGeneratingSeq`, rapid Banach Cauchy streams
  `IsRapidCauchyBanach`, and the Banach Cauchy representation `banachCauchyRep` on complete real
  normed spaces, together with modulus error bounds and sufficient criteria.

## Main declarations

- `Computability.evalRatComb`, `Computability.ratLinearSpan`,
  `Computability.ratLinearSpan_eq_span_rat`, `Computability.ratCombSeq`: formal rational linear
  combinations, the rational linear span, and the canonical numbering $\alpha_e : \mathbb{N} \to X$.
- `Computability.codeAdd`, `Computability.codeSMul`, `Computability.codeNeg`,
  `Computability.codeSub`, `Computability.codeBasis`, `Computability.codeZero`: computable index
  operations on `ratCombSeq` codes.
- `Computability.IsEffectiveGeneratingSeq`, `Computability.IsRapidCauchyBanach`,
  `Computability.banachCauchyRep`, `Computability.norm_sub_ratCombSeq_le_of_mem_banachCauchyRep`,
  `Computability.mem_banachCauchyRep_of_norm_sub_le`: effective generating sequences and the Banach
  Cauchy representation $\delta_X$.

## References

* Francesco Caravelli, Jean-Charles Delvenne, *Analog and Symbolic Computation through the
  Koopman Framework*, arXiv:2510.05863 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology

namespace Computability

open Weihrauch

/-! ### Formal rational combinations, rational span, and canonical numbering -/

section AlgebraicCombinations

private lemma ofNat_encode_ratList (c : List ℚ) :
    Denumerable.ofNat (List ℚ) (@Encodable.encode (List ℚ) Primcodable.toEncodable c) = c :=
  Denumerable.ofNat_encode c

section ModuleVars

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Evaluates a finite list of rational coefficients $c = [q_0, \dots, q_{L-1}]$ against a sequence
$e : \mathbb{N} \to X$ in an $\mathbb{R}$-module as $\sum_{k=0}^{L-1} (q_k : \mathbb{R}) \cdot e_k$,
mapping the empty list to $0$. -/
def evalRatComb (e : ℕ → X) : List ℚ → X
  | [] => 0
  | q :: cs => (q : ℝ) • e 0 + evalRatComb (fun k ↦ e (k + 1)) cs

/-- Recursive characterization of `evalRatComb` by cases on `c : List ℚ`. -/
theorem evalRatComb_def (e : ℕ → X) (c : List ℚ) :
    evalRatComb e c =
      match c with
      | [] => 0
      | q :: cs => (q : ℝ) • e 0 + evalRatComb (fun k ↦ e (k + 1)) cs := by
  cases c <;> rfl

/-- Evaluating the empty rational coefficient list yields `0`. -/
@[simp, grind =] theorem evalRatComb_nil (e : ℕ → X) : evalRatComb e [] = 0 := by rfl

/-- Evaluating `q :: cs` against `e` adds `(q : ℝ) • e 0` to the evaluation of `cs` against the
shifted sequence `fun k ↦ e (k + 1)`. -/
@[simp, grind =] theorem evalRatComb_cons (e : ℕ → X) (q : ℚ) (cs : List ℚ) :
    evalRatComb e (q :: cs) = (q : ℝ) • e 0 + evalRatComb (fun k ↦ e (k + 1)) cs := by rfl

/-- Evaluating any rational coefficient list against the constantly zero sequence yields `0`. -/
@[simp, grind =] theorem evalRatComb_zero_seq (c : List ℚ) :
    evalRatComb (fun _ : ℕ ↦ (0 : X)) c = 0 := by
  induction c with
  | nil => rfl
  | cons q cs ih => simp [ih]

/-- Evaluating `c` against a constant sequence `(fun _ ↦ x)` scales `x` by `(c.sum : ℝ)`. -/
theorem evalRatComb_const_seq (x : X) (c : List ℚ) :
    evalRatComb (fun _ : ℕ ↦ x) c = (c.sum : ℝ) • x := by
  induction c with
  | nil => simp
  | cons q cs ih => simp [ih, Rat.cast_add, add_smul]

/-- `evalRatComb` intertwines `ratCombAdd` on `List ℚ` with vector addition in `X`. -/
@[simp, grind =] theorem evalRatComb_ratCombAdd (e : ℕ → X) (c₁ c₂ : List ℚ) :
    evalRatComb e (ratCombAdd c₁ c₂) = evalRatComb e c₁ + evalRatComb e c₂ := by
  induction c₁ generalizing e c₂ with
  | nil => simp
  | cons a l₁ ih =>
    rcases c₂ with _ | ⟨b, l₂⟩
    · simp
    · simp only [ratCombAdd_cons_cons, evalRatComb_cons, Rat.cast_add, add_smul, ih]; abel

/-- `evalRatComb` intertwines `ratCombSMul r` on `List ℚ` with scalar multiplication by
`(r : ℝ)`. -/
@[simp, grind =] theorem evalRatComb_ratCombSMul (e : ℕ → X) (r : ℚ) (c : List ℚ) :
    evalRatComb e (ratCombSMul r c) = (r : ℝ) • evalRatComb e c := by
  induction c generalizing e with
  | nil => simp
  | cons a cs ih => simp [evalRatComb_cons, ih, Rat.cast_mul, mul_smul, smul_add]

/-- `evalRatComb` intertwines `ratCombNeg` on `List ℚ` with vector negation in `X`. -/
@[simp, grind =] theorem evalRatComb_ratCombNeg (e : ℕ → X) (c : List ℚ) :
    evalRatComb e (ratCombNeg c) = -evalRatComb e c := by
  induction c generalizing e with
  | nil => simp
  | cons a cs ih =>
    simp only [ratCombNeg_cons, evalRatComb_cons, Rat.cast_neg, neg_smul, ih, neg_add_rev]; abel

/-- `evalRatComb` intertwines `ratCombSub` on `List ℚ` with vector subtraction in `X`. -/
@[grind =] theorem evalRatComb_ratCombSub (e : ℕ → X) (c₁ c₂ : List ℚ) :
    evalRatComb e (ratCombSub c₁ c₂) = evalRatComb e c₁ - evalRatComb e c₂ := by
  rw [ratCombSub_def, evalRatComb_ratCombAdd, evalRatComb_ratCombNeg, sub_eq_add_neg]

/-- Evaluating the `k`-th standard basis coefficient list `ratCombBasis k` returns `e k`. -/
@[simp, grind =] theorem evalRatComb_ratCombBasis (e : ℕ → X) (k : ℕ) :
    evalRatComb e (ratCombBasis k) = e k := by
  induction k generalizing e with
  | zero => simp
  | succ k ih => simp [ih]

/-- Every `ℝ`-linear map `f : X →ₗ[ℝ] Y` commutes with `evalRatComb`. -/
theorem map_evalRatComb {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (f : X →ₗ[ℝ] Y) (e : ℕ → X) (c : List ℚ) :
    f (evalRatComb e c) = evalRatComb (fun k ↦ f (e k)) c := by
  induction c generalizing e with
  | nil => simp
  | cons q cs ih => simp [ih]

/-- The rational linear span $E_{\mathbb{Q}} = \{ \mathrm{evalRatComb}\,e\,c : c \in
\mathrm{List}\,\mathbb{Q} \}$ of a sequence $e : \mathbb{N} \to X$. -/
def ratLinearSpan (e : ℕ → X) : Set X := Set.range (evalRatComb e)

/-- Definitional equality for `ratLinearSpan`. -/
theorem ratLinearSpan_def (e : ℕ → X) : ratLinearSpan e = Set.range (evalRatComb e) := by rfl

/-- A vector belongs to `ratLinearSpan e` iff it equals `evalRatComb e c` for some rational
coefficient list `c`. -/
@[simp, grind =] theorem mem_ratLinearSpan_iff {e : ℕ → X} {u : X} :
    u ∈ ratLinearSpan e ↔ ∃ c : List ℚ, evalRatComb e c = u := Iff.rfl

/-- Zero belongs to `ratLinearSpan e`. -/
theorem zero_mem_ratLinearSpan (e : ℕ → X) : (0 : X) ∈ ratLinearSpan e :=
  ⟨[], evalRatComb_nil e⟩

/-- Every generating vector `e k` belongs to `ratLinearSpan e`. -/
theorem apply_mem_ratLinearSpan (e : ℕ → X) (k : ℕ) : e k ∈ ratLinearSpan e :=
  ⟨ratCombBasis k, evalRatComb_ratCombBasis e k⟩

/-- `ratLinearSpan e` is closed under addition. -/
theorem add_mem_ratLinearSpan {e : ℕ → X} {u v : X}
    (hu : u ∈ ratLinearSpan e) (hv : v ∈ ratLinearSpan e) :
    u + v ∈ ratLinearSpan e := by
  obtain ⟨c₁, rfl⟩ := hu; obtain ⟨c₂, rfl⟩ := hv
  exact ⟨ratCombAdd c₁ c₂, evalRatComb_ratCombAdd e c₁ c₂⟩

/-- `ratLinearSpan e` is closed under negation. -/
theorem neg_mem_ratLinearSpan {e : ℕ → X} {u : X} (hu : u ∈ ratLinearSpan e) :
    -u ∈ ratLinearSpan e := by
  obtain ⟨c, rfl⟩ := hu; exact ⟨ratCombNeg c, evalRatComb_ratCombNeg e c⟩

/-- `ratLinearSpan e` is closed under subtraction. -/
theorem sub_mem_ratLinearSpan {e : ℕ → X} {u v : X}
    (hu : u ∈ ratLinearSpan e) (hv : v ∈ ratLinearSpan e) :
    u - v ∈ ratLinearSpan e := by
  obtain ⟨c₁, rfl⟩ := hu; obtain ⟨c₂, rfl⟩ := hv
  exact ⟨ratCombSub c₁ c₂, evalRatComb_ratCombSub e c₁ c₂⟩

/-- `ratLinearSpan e` is closed under rational scalar multiplication `(r : ℝ) • u`. -/
theorem rat_smul_mem_ratLinearSpan {e : ℕ → X} (r : ℚ) {u : X}
    (hu : u ∈ ratLinearSpan e) : (r : ℝ) • u ∈ ratLinearSpan e := by
  obtain ⟨c, rfl⟩ := hu; exact ⟨ratCombSMul r c, evalRatComb_ratCombSMul e r c⟩

/-- Any `ℝ`-submodule `S` containing every `e k` contains `ratLinearSpan e`. -/
theorem ratLinearSpan_subset_submodule {e : ℕ → X} {S : Submodule ℝ X}
    (he : ∀ k : ℕ, e k ∈ S) : ratLinearSpan e ⊆ (S : Set X) := by
  rintro _ ⟨c, rfl⟩
  induction c generalizing e with
  | nil => exact S.zero_mem
  | cons q cs ih => exact S.add_mem (S.smul_mem (q : ℝ) (he 0)) (ih fun k ↦ he (k + 1))

/-- `ratLinearSpan e` coincides with `Submodule.span ℚ (Set.range e)` when `X` is viewed as a
`ℚ`-module via `algebraMap ℚ ℝ`. -/
theorem ratLinearSpan_eq_span_rat (e : ℕ → X) :
    let _ : Module ℚ X := Module.compHom X (algebraMap ℚ ℝ)
    ratLinearSpan e = ((Submodule.span ℚ (Set.range e) : Submodule ℚ X) : Set X) := by
  let _ : Module ℚ X := Module.compHom X (algebraMap ℚ ℝ)
  have hsmul_eq : ∀ (r : ℚ) (x : X), r • x = (r : ℝ) • x := fun _ _ ↦ rfl
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    induction c generalizing e with
    | nil => exact Submodule.zero_mem _
    | cons q cs ih =>
      rw [evalRatComb_cons, ← hsmul_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ q (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨k + 1, rfl⟩)
          (ih (fun k ↦ e (k + 1))))
  · let S : Submodule ℚ X :=
      { carrier := ratLinearSpan e
        zero_mem' := zero_mem_ratLinearSpan e
        add_mem' := add_mem_ratLinearSpan
        smul_mem' := fun r _ hu ↦ by rw [hsmul_eq]; exact rat_smul_mem_ratLinearSpan r hu }
    have hrange : Set.range e ⊆ (S : Set X) := by
      rintro _ ⟨k, rfl⟩; exact apply_mem_ratLinearSpan e k
    exact Submodule.span_le.mpr hrange

/-- Canonical numbering $\alpha_e : \mathbb{N} \to X$ of formal rational linear combinations of $e$,
decoding $m \in \mathbb{N}$ via `Denumerable.ofNat (List ℚ) m`. -/
def ratCombSeq (e : ℕ → X) (m : ℕ) : X := evalRatComb e (Denumerable.ofNat (List ℚ) m)

/-- Definitional equality for `ratCombSeq`. -/
theorem ratCombSeq_def (e : ℕ → X) (m : ℕ) :
    ratCombSeq e m = evalRatComb e (Denumerable.ofNat (List ℚ) m) := by rfl

/-- The range of the canonical numbering `ratCombSeq e` is `ratLinearSpan e`. -/
@[simp, grind =] theorem range_ratCombSeq (e : ℕ → X) :
    Set.range (ratCombSeq e) = ratLinearSpan e := by
  ext u; simp only [Set.mem_range, ratCombSeq_def, mem_ratLinearSpan_iff]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨Denumerable.ofNat (List ℚ) m, hm⟩,
    fun ⟨c, hc⟩ ↦ ⟨@Encodable.encode (List ℚ) Primcodable.toEncodable c,
      by rwa [ofNat_encode_ratList]⟩⟩

/-- Every `ratCombSeq e m` lies in `ratLinearSpan e`. -/
theorem ratCombSeq_mem_ratLinearSpan (e : ℕ → X) (m : ℕ) :
    ratCombSeq e m ∈ ratLinearSpan e :=
  ⟨Denumerable.ofNat (List ℚ) m, rfl⟩

/-- Every `ℝ`-linear map commutes with `ratCombSeq`. -/
theorem map_ratCombSeq {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (f : X →ₗ[ℝ] Y) (e : ℕ → X) (m : ℕ) :
    f (ratCombSeq e m) = ratCombSeq (fun k ↦ f (e k)) m :=
  map_evalRatComb f e (Denumerable.ofNat (List ℚ) m)

end ModuleVars

/-! ### Computable index operations on `ratCombSeq` codes -/

/-- Index operation $\sigma_+ : \mathbb{N} \to \mathbb{N} \to \mathbb{N}$ encoding addition of
formal rational combinations. -/
def codeAdd (m₁ m₂ : ℕ) : ℕ :=
  @Encodable.encode (List ℚ) Primcodable.toEncodable
    (ratCombAdd (Denumerable.ofNat (List ℚ) m₁) (Denumerable.ofNat (List ℚ) m₂))

/-- Definitional equality for `codeAdd`. -/
theorem codeAdd_def (m₁ m₂ : ℕ) :
    codeAdd m₁ m₂ = @Encodable.encode (List ℚ) Primcodable.toEncodable
      (ratCombAdd (Denumerable.ofNat (List ℚ) m₁) (Denumerable.ofNat (List ℚ) m₂)) := by rfl

/-- `codeAdd` is binary computable. -/
theorem computable_codeAdd : Computable₂ codeAdd :=
  Computable₂.mk <| Computable.encode.comp <|
    computable_ratCombAdd.comp ((Computable.ofNat (List ℚ)).comp Computable.fst)
      ((Computable.ofNat (List ℚ)).comp Computable.snd)

/-- `ratCombSeq e` maps `codeAdd m₁ m₂` to `ratCombSeq e m₁ + ratCombSeq e m₂`. -/
@[simp, grind =] theorem ratCombSeq_codeAdd {X : Type*} [AddCommGroup X] [Module ℝ X]
    (e : ℕ → X) (m₁ m₂ : ℕ) :
    ratCombSeq e (codeAdd m₁ m₂) = ratCombSeq e m₁ + ratCombSeq e m₂ := by
  simp [ratCombSeq_def, codeAdd_def]

/-- Index operation $\sigma_\cdot : \mathbb{N} \to \mathbb{N} \to \mathbb{N}$ encoding
multiplication of a formal rational combination code $m$ by $\nu_{\mathbb{Q}}(i)$. -/
def codeSMul (i m : ℕ) : ℕ :=
  @Encodable.encode (List ℚ) Primcodable.toEncodable
    (ratCombSMul (Denumerable.ofNat ℚ i) (Denumerable.ofNat (List ℚ) m))

/-- Definitional equality for `codeSMul`. -/
theorem codeSMul_def (i m : ℕ) :
    codeSMul i m = @Encodable.encode (List ℚ) Primcodable.toEncodable
      (ratCombSMul (Denumerable.ofNat ℚ i) (Denumerable.ofNat (List ℚ) m)) := by rfl

/-- `codeSMul` is binary computable. -/
theorem computable_codeSMul : Computable₂ codeSMul :=
  Computable₂.mk <| Computable.encode.comp <|
    computable_ratCombSMul.comp ((Computable.ofNat ℚ).comp Computable.fst)
      ((Computable.ofNat (List ℚ)).comp Computable.snd)

/-- `ratCombSeq e` maps `codeSMul i m` to `(Denumerable.ofNat ℚ i : ℝ) • ratCombSeq e m`. -/
@[simp, grind =] theorem ratCombSeq_codeSMul {X : Type*} [AddCommGroup X] [Module ℝ X]
    (e : ℕ → X) (i m : ℕ) :
    ratCombSeq e (codeSMul i m) = (Denumerable.ofNat ℚ i : ℝ) • ratCombSeq e m := by
  simp [ratCombSeq_def, codeSMul_def]

/-- Index operation encoding negation of a formal rational combination. -/
def codeNeg (m : ℕ) : ℕ :=
  @Encodable.encode (List ℚ) Primcodable.toEncodable (ratCombNeg (Denumerable.ofNat (List ℚ) m))

/-- Definitional equality for `codeNeg`. -/
theorem codeNeg_def (m : ℕ) :
    codeNeg m = @Encodable.encode (List ℚ) Primcodable.toEncodable
      (ratCombNeg (Denumerable.ofNat (List ℚ) m)) := by rfl

/-- `codeNeg` is computable. -/
theorem computable_codeNeg : Computable codeNeg :=
  Computable.encode.comp (computable_ratCombNeg.comp (Computable.ofNat (List ℚ)))

/-- `ratCombSeq e` maps `codeNeg m` to `-ratCombSeq e m`. -/
@[simp, grind =] theorem ratCombSeq_codeNeg {X : Type*} [AddCommGroup X] [Module ℝ X]
    (e : ℕ → X) (m : ℕ) :
    ratCombSeq e (codeNeg m) = -ratCombSeq e m := by
  simp [ratCombSeq_def, codeNeg_def]

/-- Index operation encoding subtraction of formal rational combinations. -/
def codeSub (m₁ m₂ : ℕ) : ℕ :=
  @Encodable.encode (List ℚ) Primcodable.toEncodable
    (ratCombSub (Denumerable.ofNat (List ℚ) m₁) (Denumerable.ofNat (List ℚ) m₂))

/-- Definitional equality for `codeSub`. -/
theorem codeSub_def (m₁ m₂ : ℕ) :
    codeSub m₁ m₂ = @Encodable.encode (List ℚ) Primcodable.toEncodable
      (ratCombSub (Denumerable.ofNat (List ℚ) m₁) (Denumerable.ofNat (List ℚ) m₂)) := by rfl

/-- `codeSub` is binary computable. -/
theorem computable_codeSub : Computable₂ codeSub :=
  Computable₂.mk <| Computable.encode.comp <|
    computable_ratCombSub.comp ((Computable.ofNat (List ℚ)).comp Computable.fst)
      ((Computable.ofNat (List ℚ)).comp Computable.snd)

/-- `ratCombSeq e` maps `codeSub m₁ m₂` to `ratCombSeq e m₁ - ratCombSeq e m₂`. -/
@[simp, grind =] theorem ratCombSeq_codeSub {X : Type*} [AddCommGroup X] [Module ℝ X]
    (e : ℕ → X) (m₁ m₂ : ℕ) :
    ratCombSeq e (codeSub m₁ m₂) = ratCombSeq e m₁ - ratCombSeq e m₂ := by
  rw [ratCombSeq_def, ratCombSeq_def, ratCombSeq_def, codeSub_def, ofNat_encode_ratList,
    evalRatComb_ratCombSub]

/-- Index operation $\iota_X : \mathbb{N} \to \mathbb{N}$ encoding the $k$-th basis vector $e_k$. -/
def codeBasis (k : ℕ) : ℕ :=
  @Encodable.encode (List ℚ) Primcodable.toEncodable (ratCombBasis k)

/-- Definitional equality for `codeBasis`. -/
theorem codeBasis_def (k : ℕ) :
    codeBasis k = @Encodable.encode (List ℚ) Primcodable.toEncodable (ratCombBasis k) := by rfl

/-- `codeBasis` is computable. -/
theorem computable_codeBasis : Computable codeBasis :=
  Computable.encode.comp computable_ratCombBasis

/-- `ratCombSeq e` maps `codeBasis k` to the `k`-th generating vector `e k`. -/
@[simp, grind =] theorem ratCombSeq_codeBasis {X : Type*} [AddCommGroup X] [Module ℝ X]
    (e : ℕ → X) (k : ℕ) :
    ratCombSeq e (codeBasis k) = e k := by
  simp [ratCombSeq_def, codeBasis_def]

/-- Code of the empty coefficient list, representing `0` in `ratCombSeq e`. -/
def codeZero : ℕ := @Encodable.encode (List ℚ) Primcodable.toEncodable []

/-- Definitional equality for `codeZero`. -/
theorem codeZero_def : codeZero = @Encodable.encode (List ℚ) Primcodable.toEncodable [] := by rfl

/-- `ratCombSeq e` maps `codeZero` to `0`. -/
@[simp, grind =] theorem ratCombSeq_codeZero {X : Type*} [AddCommGroup X] [Module ℝ X]
    (e : ℕ → X) : ratCombSeq e codeZero = 0 := by
  simp [ratCombSeq_def, codeZero_def]

end AlgebraicCombinations

/-! ### Effective generating sequences and the Banach Cauchy representation -/

section BanachCauchyRepresentation

/-- A sequence $e : \mathbb{N} \to X$ in a real normed space is an effective generating sequence if
its rational linear span `ratLinearSpan e` is norm-dense in $X$ and the norm sequence
$m \mapsto \|\alpha_e(m)\|$ is `(Representation.natRep, cauchyRepReal)`-computable. -/
def IsEffectiveGeneratingSeq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : ℕ → X) : Prop :=
  Dense (ratLinearSpan e) ∧
    IsComputableMap Representation.natRep cauchyRepReal
      ((fun m : ℕ ↦ ‖ratCombSeq e m‖) : ℕ →. ℝ)

/-- Definitional equality for `IsEffectiveGeneratingSeq`. -/
theorem isEffectiveGeneratingSeq_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : ℕ → X) :
    IsEffectiveGeneratingSeq e =
      (Dense (ratLinearSpan e) ∧
        IsComputableMap Representation.natRep cauchyRepReal
          ((fun m : ℕ ↦ ‖ratCombSeq e m‖) : ℕ →. ℝ)) := by rfl

/-- Unfolded characterization of `IsEffectiveGeneratingSeq`. -/
@[simp, grind =] theorem isEffectiveGeneratingSeq_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {e : ℕ → X} :
    IsEffectiveGeneratingSeq e ↔
      Dense (ratLinearSpan e) ∧
        IsComputableMap Representation.natRep cauchyRepReal
          ((fun m : ℕ ↦ ‖ratCombSeq e m‖) : ℕ →. ℝ) := Iff.rfl

/-- An effective generating sequence has norm-dense rational linear span. -/
theorem IsEffectiveGeneratingSeq.dense {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {e : ℕ → X} (he : IsEffectiveGeneratingSeq e) : Dense (ratLinearSpan e) := he.1

/-- For an effective generating sequence, $m \mapsto \|\alpha_e(m)\|$ is computable into
`cauchyRepReal`. -/
theorem IsEffectiveGeneratingSeq.isComputableMap_norm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {e : ℕ → X} (he : IsEffectiveGeneratingSeq e) :
    IsComputableMap Representation.natRep cauchyRepReal
      ((fun m : ℕ ↦ ‖ratCombSeq e m‖) : ℕ →. ℝ) := he.2

/-- A stream $p : \mathbb{N} \to \mathbb{N}$ is a rapid Banach Cauchy stream with respect to $e$ if
$\|\alpha_e(p(m)) - \alpha_e(p(n))\| \le 2^{-m}$ for all $m \le n$. -/
def IsRapidCauchyBanach {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : ℕ → X) (p : ℕ → ℕ) : Prop :=
  ∀ ⦃m n : ℕ⦄, m ≤ n →
    ‖ratCombSeq e (p m) - ratCombSeq e (p n)‖ ≤ (2 : ℝ) ^ (-(m : ℤ))

/-- Definitional equality for `IsRapidCauchyBanach`. -/
theorem isRapidCauchyBanach_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : ℕ → X) (p : ℕ → ℕ) :
    IsRapidCauchyBanach e p =
      ∀ ⦃m n : ℕ⦄, m ≤ n →
        ‖ratCombSeq e (p m) - ratCombSeq e (p n)‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by rfl

/-- Unfolded characterization of `IsRapidCauchyBanach`. -/
@[simp, grind =] theorem isRapidCauchyBanach_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {e : ℕ → X} {p : ℕ → ℕ} :
    IsRapidCauchyBanach e p ↔
      ∀ ⦃m n : ℕ⦄, m ≤ n →
        ‖ratCombSeq e (p m) - ratCombSeq e (p n)‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := Iff.rfl

/-- Every rapid Banach Cauchy stream decodes to a Cauchy sequence in $X$. -/
theorem IsRapidCauchyBanach.cauchySeq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {e : ℕ → X} {p : ℕ → ℕ} (hp : IsRapidCauchyBanach e p) :
    CauchySeq fun m ↦ ratCombSeq e (p m) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  have htend : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) Filter.atTop (𝓝 0) := by
    simpa only [zpow_neg, zpow_natCast, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [dist_eq_norm]
  rcases le_total m n with hmn | hnm
  · exact (hp hmn).trans_lt ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans_lt hN)
  · rw [norm_sub_rev]
    exact (hp hnm).trans_lt ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans_lt hN)

private lemma isRapidCauchyBanach_and_tendsto_of_norm_sub_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {e : ℕ → X} {p : ℕ → ℕ} {x : X}
    (h : ∀ m : ℕ, ‖x - ratCombSeq e (p m)‖ ≤ (2 : ℝ) ^ (-((m : ℤ) + 1))) :
    IsRapidCauchyBanach e p ∧
      Filter.Tendsto (fun m ↦ ratCombSeq e (p m)) Filter.atTop (𝓝 x) := by
  refine ⟨fun m n hmn ↦ ?_, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  · have hexp : -((n : ℤ) + 1) ≤ -((m : ℤ) + 1) := by omega
    have hn := (h n).trans (zpow_le_zpow_right₀ (by norm_num) hexp)
    have htri : ‖ratCombSeq e (p m) - ratCombSeq e (p n)‖ ≤
        ‖x - ratCombSeq e (p m)‖ + ‖x - ratCombSeq e (p n)‖ := by
      have heq : ratCombSeq e (p m) - ratCombSeq e (p n) =
          (x - ratCombSeq e (p n)) - (x - ratCombSeq e (p m)) := by abel
      rw [heq]; exact (norm_sub_le _ _).trans_eq (add_comm _ _)
    refine htri.trans ((add_le_add (h m) hn).trans_eq ?_)
    rw [show -((m : ℤ) + 1) = -(m : ℤ) - 1 by omega,
      zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
  · have htend : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) Filter.atTop (𝓝 0) := by
      simpa only [zpow_neg, zpow_natCast, inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    exact (h m).trans_lt ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans_lt hN)

/-- The Banach Cauchy representation $\delta_X$ of a real Banach space $X$ induced by a sequence
$e : \mathbb{N} \to X$ with norm-dense rational linear span `hdense : Dense (ratLinearSpan e)`. -/
noncomputable def banachCauchyRep {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {e : ℕ → X} (hdense : Dense (ratLinearSpan e)) : Representation X where
  toPFun p := ⟨IsRapidCauchyBanach e p,
    fun hp ↦ Classical.choose (cauchySeq_tendsto_of_complete hp.cauchySeq)⟩
  surjective x := by
    classical
    have hex : ∀ m : ℕ, ∃ k : ℕ,
        ‖x - ratCombSeq e k‖ ≤ (2 : ℝ) ^ (-((m : ℤ) + 1)) := fun m ↦ by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((m : ℤ) + 1)) := zpow_pos (by positivity) _
      obtain ⟨u, hu_mem, hu_dist⟩ := Metric.mem_closure_iff.mp (hdense x) _ hpos
      rw [← range_ratCombSeq] at hu_mem
      obtain ⟨k, rfl⟩ := hu_mem; rw [dist_eq_norm] at hu_dist; exact ⟨k, hu_dist.le⟩
    choose p hp using hex
    obtain ⟨hcau, htend⟩ := isRapidCauchyBanach_and_tendsto_of_norm_sub_le hp
    exact ⟨p, hcau, tendsto_nhds_unique
      (Classical.choose_spec (cauchySeq_tendsto_of_complete hcau.cauchySeq)) htend⟩

/-- Definitional evaluation formula for `banachCauchyRep`. -/
theorem banachCauchyRep_apply_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {e : ℕ → X} (hdense : Dense (ratLinearSpan e)) (p : ℕ → ℕ) :
    banachCauchyRep hdense p =
      ⟨IsRapidCauchyBanach e p,
        fun hp ↦ Classical.choose (cauchySeq_tendsto_of_complete hp.cauchySeq)⟩ := by rfl

/-- `banachCauchyRep hdense p` is defined iff `p` is a rapid Banach Cauchy stream for `e`. -/
@[simp, grind =] theorem dom_banachCauchyRep_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {e : ℕ → X} {hdense : Dense (ratLinearSpan e)}
    {p : ℕ → ℕ} :
    (banachCauchyRep hdense p).Dom ↔ IsRapidCauchyBanach e p := Iff.rfl

/-- `x ∈ banachCauchyRep hdense p` iff `p` is a rapid Banach Cauchy stream for `e` whose decoded
sequence `fun m ↦ ratCombSeq e (p m)` converges to `x`. -/
@[simp, grind =] theorem mem_banachCauchyRep_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {e : ℕ → X} {hdense : Dense (ratLinearSpan e)}
    {p : ℕ → ℕ} {x : X} :
    x ∈ banachCauchyRep hdense p ↔
      IsRapidCauchyBanach e p ∧
        Filter.Tendsto (fun m ↦ ratCombSeq e (p m)) Filter.atTop (𝓝 x) := by
  rw [banachCauchyRep_apply_def, Part.mem_mk_iff]
  exact ⟨fun ⟨hp, hx⟩ ↦ ⟨hp, hx ▸ Classical.choose_spec
      (cauchySeq_tendsto_of_complete hp.cauchySeq)⟩,
    fun ⟨hp, htend⟩ ↦ ⟨hp, tendsto_nhds_unique
      (Classical.choose_spec (cauchySeq_tendsto_of_complete hp.cauchySeq)) htend⟩⟩

/-- Error bound for `banachCauchyRep`-names: if $x \in \delta_X(p)$, then
$\|x - \alpha_e(p(m))\| \le 2^{-m}$ for every $m \in \mathbb{N}$. -/
theorem norm_sub_ratCombSeq_le_of_mem_banachCauchyRep {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {e : ℕ → X} {hdense : Dense (ratLinearSpan e)}
    {p : ℕ → ℕ} {x : X} (hx : x ∈ banachCauchyRep hdense p) (m : ℕ) :
    ‖x - ratCombSeq e (p m)‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
  obtain ⟨hp, htend⟩ := mem_banachCauchyRep_iff.mp hx
  have hlim := (tendsto_const_nhds (x := ratCombSeq e (p m)).sub htend).norm
  rw [norm_sub_rev]; refine le_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_ge_atTop m] with n hmn using hp hmn

/-- Sufficient modulus criterion for `banachCauchyRep`-names: if
$\|x - \alpha_e(p(m))\| \le 2^{-(m+1)}$ for all $m \in \mathbb{N}$, then $x \in \delta_X(p)$. -/
theorem mem_banachCauchyRep_of_norm_sub_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {e : ℕ → X} {hdense : Dense (ratLinearSpan e)}
    {p : ℕ → ℕ} {x : X}
    (h : ∀ m : ℕ, ‖x - ratCombSeq e (p m)‖ ≤ (2 : ℝ) ^ (-((m : ℤ) + 1))) :
    x ∈ banachCauchyRep hdense p :=
  mem_banachCauchyRep_iff.mpr (isRapidCauchyBanach_and_tendsto_of_norm_sub_le h)

end BanachCauchyRepresentation

end Computability
