module

public import PaperLib.Logic.AlgebraicLogic.Matrix
public import PaperLib.ModelTheory.UniversalAlgebra.Quasivariety
public import PaperLib.ModelTheory.UniversalAlgebra.Subdirect

import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Topology.Compactness.Compact

/-!
# Leibniz and Suszko Congruences, Reduced Matrices, and the Algebraic Counterpart

General reduction theory of logical matrices and structural sentential consequence relations over
arbitrary first-order languages `L`: congruence compatibility with designated subsets, the Leibniz
congruence `leibnizCong` defined by parametric polynomial indiscernibility and its characterization
as the greatest congruence compatible with a subset, generated logic filters `filterGen`, the Suszko
congruence `suszkoCong`, Leibniz-reduced and Suszko-reduced matrix models, compatible quotient
matrices and Suszko quotients preserving matrix consequence, `n`-valued logics (`IsNValuedAt`), the
algebraic counterpart `algClass`, the isomorphism, subdirect-product, and quasivariety class
operators (`classI`, `classPs`, `classISP`), closure of `algClass` under isomorphisms and subdirect
products, the Burris–Sankappanavar kernel-intersection characterization of `classISP {B}`, the
Tychonoff compactness characterization of `classISP {A}` via finitary quasi-identities for finite
`A`, and the `2`-valued reducedness benchmark on `boolClassicalMatrix`.

## Main declarations

- `FirstOrder.Language.Congruence.IsCompatibleWith`, `FirstOrder.Language.leibnizCong`,
  `FirstOrder.Language.leibnizCong_isCompatibleWith`, `FirstOrder.Language.le_leibnizCong_iff`,
  `FirstOrder.Language.leibnizCong_preimage_of_surjective`: congruence compatibility with subsets
  and the Leibniz congruence as the greatest compatible congruence.
- `FirstOrder.Language.VarSententialLogic.filterGen`, `FirstOrder.Language.suszkoCong`,
  `FirstOrder.Language.suszkoCong_rel`, `FirstOrder.Language.le_suszkoCong_iff`,
  `FirstOrder.Language.suszkoCong_le_leibnizCong`: generated logic filters and the Suszko
  congruence.
- `FirstOrder.Language.LogicalMatrix.IsLeibnizReduced`,
  `FirstOrder.Language.LogicalMatrix.IsReducedModelOf`,
  `FirstOrder.Language.LogicalMatrix.quotient`, `FirstOrder.Language.LogicalMatrix.suszkoQuotient`,
  `FirstOrder.Language.LogicalMatrix.entails_quotient_iff`,
  `FirstOrder.Language.LogicalMatrix.entails_suszkoQuotient_iff`,
  `FirstOrder.Language.LogicalMatrix.suszkoQuotient_isReducedModelOf`: reduced matrix models and
  consequence-preserving compatible/Suszko quotient matrices.
- `FirstOrder.Language.VarSententialLogic.IsNValuedAt`,
  `FirstOrder.Language.VarSententialLogic.IsNValuedAt.le_card_of_isCharacteristicFor`,
  `FirstOrder.Language.VarSententialLogic.algClass`: `n`-valued sentential logics and the algebraic
  counterpart `Alg(Λ)` of carrier reducts of reduced matrix models.
- `FirstOrder.Language.classI`, `FirstOrder.Language.classPs`, `FirstOrder.Language.classISP`,
  `FirstOrder.Language.classI_algClass`, `FirstOrder.Language.classPs_algClass`,
  `FirstOrder.Language.mem_algClass_of_isSubdirect`: isomorphism, subdirect-product, and `ISP`
  class operators together with closure of `Λ.algClass`.
- `FirstOrder.Language.mem_classISP_singleton_of_iInf_ker_eq_bot`,
  `FirstOrder.Language.mem_classISP_singleton_iff_exists_hom_iInf_ker_eq_bot`,
  `FirstOrder.Language.mem_classISP_singleton_iff_forall_ne_exists_hom`,
  `FirstOrder.Language.mem_classISP_singleton_tfae`: Burris–Sankappanavar kernel-intersection
  characterizations of `classISP {B}`.
- `FirstOrder.Language.mem_classISP_singleton_iff_forall_quasiIdentity`: Tychonoff compactness
  characterization of `classISP {A}` by finitary quasi-identities for finite `A`.
- `FirstOrder.Language.boolClassicalMatrix_isReducedModelOf`,
  `FirstOrder.Language.isNValuedAt_two_boolClassicalLogic_nat`: classical Boolean `2`-valued
  benchmark.

## References

* Blok, W. J. & Pigozzi, D. (1989), Algebraizable Logics, Memoirs of the AMS 396 — missing
  bibliographic citation for Blok-Pigozzi algebraizability and defining equation/equivalence
  formula transformers.
* Blok, W. J. & Jónsson, B. (2006), Equivalence of consequence operations, Studia Logica
  83(1-3), 91-110 — missing bibliographic citation for cross-language deductive equivalence
  (DeductivelyEquivWith)
* Czelakowski, J. (2001), Protoalgebraic Logics, Trends in Logic 10, Kluwer — missing
  bibliographic citation for Czelakowski's finite-matrix theorem and deduction-detachment
  theory.
* Massimiliano Carrara, Michele Pra Baldi, *The external version of a subclassical logic*,
  arXiv:2502.08257 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u v uV w w'

open FirstOrder
open CategoryTheory (Bundled)

namespace FirstOrder.Language

/-! ### Congruence Compatibility and the Leibniz Congruence (`leibnizCong`) -/

namespace Congruence

section Compatibility

variable {L : Language.{u, v}} {A : Type w} [L.Structure A]

/-- An `L`-congruence `c` on `A` is *compatible* with a subset `F : Set A` if `c`-congruent elements
have identical membership in `F`. -/
def IsCompatibleWith (c : L.Congruence A) (F : Set A) : Prop :=
  ∀ ⦃a b : A⦄, c a b → (a ∈ F ↔ b ∈ F)

/-- Definitional equality for `Congruence.IsCompatibleWith`. -/
theorem isCompatibleWith_def (c : L.Congruence A) (F : Set A) :
    c.IsCompatibleWith F = ∀ ⦃a b : A⦄, c a b → (a ∈ F ↔ b ∈ F) := by rfl

/-- Unfolding characterization for `Congruence.IsCompatibleWith`. -/
@[grind =] theorem isCompatibleWith_iff {c : L.Congruence A} {F : Set A} :
    c.IsCompatibleWith F ↔ ∀ ⦃a b : A⦄, c a b → (a ∈ F ↔ b ∈ F) := by rfl

/-- Compatibility of `c` with `F` transfers membership across `c a b`. -/
theorem IsCompatibleWith.mem_iff {c : L.Congruence A} {F : Set A} (hc : c.IsCompatibleWith F)
    {a b : A} (hab : c a b) : a ∈ F ↔ b ∈ F := hc hab

/-- One-sided implication criterion for `c.IsCompatibleWith F` using symmetry of `c`. -/
theorem isCompatibleWith_iff_imp {c : L.Congruence A} {F : Set A} :
    c.IsCompatibleWith F ↔ ∀ ⦃a b : A⦄, c a b → a ∈ F → b ∈ F :=
  ⟨fun hc _ _ hab ha ↦ (hc hab).mp ha, fun h _ _ hab ↦ ⟨h hab, h (c.symm hab)⟩⟩

/-- Every congruence is compatible with the empty set `∅`. -/
@[simp] theorem isCompatibleWith_empty (c : L.Congruence A) : c.IsCompatibleWith (∅ : Set A) :=
  fun _ _ _ ↦ Iff.rfl

/-- Every congruence is compatible with `Set.univ`. -/
@[simp] theorem isCompatibleWith_univ (c : L.Congruence A) :
    c.IsCompatibleWith (Set.univ : Set A) := fun _ _ _ ↦ Iff.rfl

/-- The equality congruence `⊥` is compatible with every subset `F : Set A`. -/
@[simp] theorem bot_isCompatibleWith (F : Set A) : (⊥ : L.Congruence A).IsCompatibleWith F :=
  fun _ _ hab ↦ by rw [bot_rel.mp hab]

/-- Downward monotonicity of `IsCompatibleWith` in the congruence argument. -/
theorem IsCompatibleWith.mono {c d : L.Congruence A} {F : Set A} (hcd : c ≤ d)
    (hd : d.IsCompatibleWith F) : c.IsCompatibleWith F := fun _ _ hab ↦ hd (hcd hab)

/-- Compatibility is preserved under set complement. -/
theorem IsCompatibleWith.compl {c : L.Congruence A} {F : Set A} (hc : c.IsCompatibleWith F) :
    c.IsCompatibleWith Fᶜ := fun _ _ hab ↦ not_congr (hc hab)

/-- Compatibility is preserved under binary set intersection. -/
theorem IsCompatibleWith.inter {c : L.Congruence A} {F G : Set A}
    (hF : c.IsCompatibleWith F) (hG : c.IsCompatibleWith G) : c.IsCompatibleWith (F ∩ G) :=
  fun _ _ hab ↦ and_congr (hF hab) (hG hab)

/-- If `c` is compatible with `F`, quotient image membership `c.toQuotient x ∈ c.toQuotient '' F`
is equivalent to `x ∈ F`. -/
theorem IsCompatibleWith.toQuotient_mem_image_iff {c : L.Congruence A} {F : Set A}
    (hc : c.IsCompatibleWith F) {x : A} : c.toQuotient x ∈ c.toQuotient '' F ↔ x ∈ F :=
  ⟨fun ⟨_, hyF, hyx⟩ ↦ (hc (toQuotient_eq_iff.mp hyx)).mp hyF,
    fun hxF ↦ Set.mem_image_of_mem c.toQuotient hxF⟩

/-- An `L`-congruence `c` is compatible with `F` iff `c.toQuotient ⁻¹' (c.toQuotient '' F) = F`. -/
theorem isCompatibleWith_iff_preimage_toQuotient_image {c : L.Congruence A} {F : Set A} :
    c.IsCompatibleWith F ↔ c.toQuotient ⁻¹' (c.toQuotient '' F) = F := by
  refine ⟨fun hc ↦ Set.ext fun x ↦ hc.toQuotient_mem_image_iff, fun hEq a b hab ↦ ?_⟩
  rw [← hEq, Set.mem_preimage, Set.mem_preimage, toQuotient_eq_iff.mpr hab]

end Compatibility

end Congruence

section LeibnizCongruence

/-- The *Leibniz congruence* `Ω^A F` of a subset `F : Set A` on an `L`-structure `A`, relating `a`
and `b` whenever every parametric unary polynomial term `t(·, p)` over `A` gives identical
membership in `F` at `a` and `b`. -/
@[expose]
def leibnizCong (L : Language.{u, v}) (A : Type w) [L.Structure A] (F : Set A) :
    L.Congruence A where
  r a b := ∀ (n : ℕ) (t : L.Term (Fin (n + 1))) (p : Fin n → A),
    t.realize (Fin.cons a p) ∈ F ↔ t.realize (Fin.cons b p) ∈ F
  iseqv :=
    ⟨fun _ _ _ _ ↦ Iff.rfl,
     fun h n t p ↦ (h n t p).symm,
     fun h₁ h₂ n t p ↦ (h₁ n t p).trans (h₂ n t p)⟩
  fun_equiv' {k} f {x y} hxy := by
    intro n t p
    let tup : ℕ → Fin k → A := fun m j ↦ if j.val < m then y j else x j
    have htup0 : tup 0 = x := funext fun j ↦ by simp [tup]
    have htupk : tup k = y := funext fun j ↦ by simp [tup, j.isLt]
    suffices hstep : ∀ m : ℕ, m ≤ k →
        (t.realize (Fin.cons (Structure.funMap f x) p) ∈ F ↔
          t.realize (Fin.cons (Structure.funMap f (tup m)) p) ∈ F) by
      simpa only [htupk] using hstep k le_rfl
    intro m hm
    induction m with
    | zero => rw [htup0]
    | succ m ih =>
      have hlt : m < k := Nat.lt_of_succ_le hm
      refine (ih (Nat.le_of_lt hlt)).trans ?_
      let idx : Fin k := ⟨m, hlt⟩
      let σ : Fin (n + 1) → L.Term (Fin (n + k + 1)) :=
        Fin.cases
          (Term.func f fun j : Fin k ↦
            if j = idx then Term.var 0 else Term.var (Fin.succ (Fin.natAdd n j)))
          (fun i : Fin n ↦ Term.var (Fin.succ (Fin.castAdd k i)))
      let s : L.Term (Fin (n + k + 1)) := t.subst σ
      let q : Fin (n + k) → A := Fin.addCases p (tup m)
      have hreal : ∀ (d : A) (g : Fin k → A),
          (∀ j : Fin k, (if j = idx then d else tup m j) = g j) →
            s.realize (Fin.cons d q) = t.realize (Fin.cons (Structure.funMap f g) p) := by
        intro d g hg
        rw [Term.realize_subst]
        congr 1; funext l
        refine Fin.cases ?_ (fun i ↦ ?_) l
        · simp only [σ, Fin.cases_zero, Fin.cons_zero, Term.realize_func]
          congr 1; funext j
          rcases eq_or_ne j idx with rfl | hj
          · simpa only [↓reduceIte, Term.realize_var, Fin.cons_zero] using hg idx
          · simp only [hj, ↓reduceIte, Term.realize_var, Fin.cons_succ, q, Fin.addCases_right]
            simpa only [hj, ↓reduceIte] using hg j
        · simp only [σ, Fin.cases_succ, Term.realize_var, Fin.cons_succ, q, Fin.addCases_left]
      have hx_eq : s.realize (Fin.cons (x idx) q) =
          t.realize (Fin.cons (Structure.funMap f (tup m)) p) :=
        hreal (x idx) (tup m) fun j ↦ by
          rcases eq_or_ne j idx with rfl | hj <;> simp [tup, idx, *]
      have hy_eq : s.realize (Fin.cons (y idx) q) =
          t.realize (Fin.cons (Structure.funMap f (tup (m + 1))) p) :=
        hreal (y idx) (tup (m + 1)) fun j ↦ by
          rcases eq_or_ne j idx with rfl | hj
          · simp [tup, idx]
          · have hne : j.val ≠ m := fun hval ↦ hj (Fin.ext hval)
            have hiff : j.val < m ↔ j.val < m + 1 :=
              ⟨Nat.lt_succ_of_lt, fun h ↦ Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hne⟩
            simp [tup, hj, hiff]
      rw [← hx_eq, ← hy_eq]
      exact hxy idx (n + k) s q

/-- Definitional equality for the underlying relation of `leibnizCong`. -/
theorem leibnizCong_def (L : Language.{u, v}) (A : Type w) [L.Structure A] (F : Set A)
    (a b : A) :
    leibnizCong L A F a b =
      ∀ (n : ℕ) (t : L.Term (Fin (n + 1))) (p : Fin n → A),
        t.realize (Fin.cons a p) ∈ F ↔ t.realize (Fin.cons b p) ∈ F := rfl

section LeibnizAPI

variable {L : Language.{u, v}} {A : Type w} [L.Structure A]

/-- Two elements `a, b : A` are related by `leibnizCong L A F` iff every `(n + 1)`-ary term `t` and
parameter tuple `p : Fin n → A` evaluate simultaneously inside or outside `F`. -/
@[simp, grind =] theorem leibnizCong_rel {F : Set A} {a b : A} :
    leibnizCong L A F a b ↔
      ∀ (n : ℕ) (t : L.Term (Fin (n + 1))) (p : Fin n → A),
        t.realize (Fin.cons a p) ∈ F ↔ t.realize (Fin.cons b p) ∈ F := Iff.rfl

/-- The Leibniz congruence `leibnizCong L A F` is always compatible with `F`. -/
theorem leibnizCong_isCompatibleWith {F : Set A} : (leibnizCong L A F).IsCompatibleWith F :=
  fun _ _ hab ↦ hab 0 (Term.var 0) Fin.elim0

/-- **Greatest Compatible Congruence Property**: an `L`-congruence `c` on `A` satisfies
`c ≤ leibnizCong L A F` if and only if `c` is compatible with `F`. -/
theorem le_leibnizCong_iff {c : L.Congruence A} {F : Set A} :
    c ≤ leibnizCong L A F ↔ c.IsCompatibleWith F := by
  refine ⟨fun h ↦ leibnizCong_isCompatibleWith.mono h, fun hc a b hab n t p ↦ ?_⟩
  exact hc.mem_iff (c.realize_term_equiv t fun i ↦ Fin.cases hab (fun j ↦ c.refl (p j)) i)

/-- `leibnizCong L A F` equals the supremum of all `L`-congruences on `A` compatible with `F`. -/
theorem leibnizCong_eq_sSup_compatible (F : Set A) :
    leibnizCong L A F = sSup {c : L.Congruence A | c.IsCompatibleWith F} :=
  le_antisymm (le_sSup leibnizCong_isCompatibleWith) (sSup_le fun _ hc ↦ le_leibnizCong_iff.mpr hc)

/-- The Leibniz congruence of the empty subset `∅` is `⊤`. -/
@[simp] theorem leibnizCong_empty : leibnizCong L A (∅ : Set A) = ⊤ :=
  eq_top_iff.mpr (le_leibnizCong_iff.mpr (Congruence.isCompatibleWith_empty ⊤))

/-- The Leibniz congruence of `Set.univ` is `⊤`. -/
@[simp] theorem leibnizCong_univ : leibnizCong L A (Set.univ : Set A) = ⊤ :=
  eq_top_iff.mpr (le_leibnizCong_iff.mpr (Congruence.isCompatibleWith_univ ⊤))

/-- The Leibniz congruence of `Fᶜ` coincides with `leibnizCong L A F`. -/
@[simp] theorem leibnizCong_compl (F : Set A) : leibnizCong L A Fᶜ = leibnizCong L A F := by
  have h₁ : (leibnizCong L A Fᶜ).IsCompatibleWith F := by
    have hc := (leibnizCong_isCompatibleWith (L := L) (A := A) (F := Fᶜ)).compl
    rwa [compl_compl] at hc
  exact le_antisymm (le_leibnizCong_iff.mpr h₁)
    (le_leibnizCong_iff.mpr leibnizCong_isCompatibleWith.compl)

/-- Along any surjective `L`-homomorphism `f : A →[L] B`, the Leibniz congruence of `f ⁻¹' G`
equals the pullback `(leibnizCong L B G).comap f`. -/
theorem leibnizCong_preimage_of_surjective {B : Type w'} [L.Structure B] {f : A →[L] B}
    (hf : Function.Surjective f) (G : Set B) :
    leibnizCong L A (f ⁻¹' G) = (leibnizCong L B G).comap f := by
  have hcons : ∀ {n : ℕ} (d : A) (p : Fin n → A),
      (f : A → B) ∘ Fin.cons d p = Fin.cons (f d) (f ∘ p) := fun d p ↦
    funext fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i
  ext a b
  simp only [leibnizCong_rel, Congruence.comap_rel, Set.mem_preimage]
  refine ⟨fun hab n t q ↦ ?_, fun hab n t p ↦ ?_⟩
  · choose p hp using fun j ↦ hf (q j)
    have hfp : (f : A → B) ∘ p = q := funext hp
    have h := hab n t p
    rwa [← HomClass.realize_term f, ← HomClass.realize_term f, hcons, hcons, hfp] at h
  · have h := hab n t (f ∘ p)
    rwa [← hcons, ← hcons, HomClass.realize_term f, HomClass.realize_term f] at h

end LeibnizAPI

end LeibnizCongruence

/-! ### Generated Filters, Suszko Congruences, Reduced Matrices, Quotients, and `n`-Valued Logics -/

namespace VarSententialLogic

section FilterGen

variable {L : Language.{u, v}} {Var : Type uV}

/-- The `Λ`-filter on `A` generated by a subset `X : Set A`, defined as the intersection of all
`Λ`-filters containing `X`. -/
def filterGen (Λ : L.VarSententialLogic Var) {A : Type w} [L.Structure A] (X : Set A) : Set A :=
  ⋂₀ {G : Set A | Λ.IsLogicFilter G ∧ X ⊆ G}

/-- Definitional equality for `VarSententialLogic.filterGen`. -/
theorem filterGen_def (Λ : L.VarSententialLogic Var) {A : Type w} [L.Structure A] (X : Set A) :
    Λ.filterGen X = ⋂₀ {G : Set A | Λ.IsLogicFilter G ∧ X ⊆ G} := by rfl

/-- Membership in `Λ.filterGen X` holds iff the element belongs to every `Λ`-filter containing
`X`. -/
@[simp, grind =] theorem mem_filterGen_iff {Λ : L.VarSententialLogic Var} {A : Type w}
  [L.Structure A]
    {X : Set A} {a : A} :
    a ∈ Λ.filterGen X ↔ ∀ (G : Set A), Λ.IsLogicFilter G → X ⊆ G → a ∈ G :=
  ⟨fun h G hG hXG ↦ h G ⟨hG, hXG⟩, fun h G ⟨hG, hXG⟩ ↦ h G hG hXG⟩

/-- `Λ.filterGen X` is always a `Λ`-filter on `A`. -/
theorem isLogicFilter_filterGen (Λ : L.VarSententialLogic Var) {A : Type w} [L.Structure A]
    (X : Set A) : Λ.IsLogicFilter (Λ.filterGen X) :=
  isLogicFilter_sInter fun _ hG ↦ hG.1

/-- Every subset `X` is contained in `Λ.filterGen X`. -/
theorem subset_filterGen (Λ : L.VarSententialLogic Var) {A : Type w} [L.Structure A] (X : Set A) :
    X ⊆ Λ.filterGen X := fun _ hx _ hG ↦ hG.2 hx

/-- For any `Λ`-filter `G` on `A`, `Λ.filterGen X ⊆ G` iff `X ⊆ G`. -/
@[simp] theorem filterGen_subset_iff {Λ : L.VarSententialLogic Var} {A : Type w} [L.Structure A]
    {X G : Set A} (hG : Λ.IsLogicFilter G) : Λ.filterGen X ⊆ G ↔ X ⊆ G :=
  ⟨(Λ.subset_filterGen X).trans, fun hXG _ ha ↦ ha G ⟨hG, hXG⟩⟩

end FilterGen

end VarSententialLogic

section SuszkoCongruence

/-- The *Suszko congruence* `Ω̃_Λ^A F` of `F : Set A` relative to a sentential logic `Λ`, defined
as the infimum of `leibnizCong L A G` over all `Λ`-filters `G ⊇ F` on `A`. -/
def suszkoCong {L : Language.{u, v}} {Var : Type uV} (Λ : L.VarSententialLogic Var) (A : Type w)
    [L.Structure A] (F : Set A) : L.Congruence A :=
  ⨅ (G : Set A) (_ : Λ.IsLogicFilter G) (_ : F ⊆ G), leibnizCong L A G

/-- Definitional equality for `suszkoCong`. -/
theorem suszkoCong_def {L : Language.{u, v}} {Var : Type uV} (Λ : L.VarSententialLogic Var)
    (A : Type w) [L.Structure A] (F : Set A) :
    suszkoCong Λ A F =
      ⨅ (G : Set A) (_ : Λ.IsLogicFilter G) (_ : F ⊆ G), leibnizCong L A G := by rfl

section SuszkoAPI

variable {L : Language.{u, v}} {Var : Type uV} {Λ : L.VarSententialLogic Var}
  {A : Type w} [L.Structure A]

/-- Explicit polynomial-equivalence characterization of `suszkoCong Λ A F` across all `Λ`-filters
`G` containing `F`. -/
@[simp, grind =] theorem suszkoCong_rel {F : Set A} {a b : A} :
    suszkoCong Λ A F a b ↔
      ∀ (G : Set A), Λ.IsLogicFilter G → F ⊆ G →
        ∀ (n : ℕ) (t : L.Term (Fin (n + 1))) (p : Fin n → A),
          t.realize (Fin.cons a p) ∈ G ↔ t.realize (Fin.cons b p) ∈ G := by
  simp [suszkoCong_def]

/-- Characterization of `suszkoCong Λ A F a b` in terms of `leibnizCong L A G a b`. -/
theorem suszkoCong_rel_iff_leibnizCong {F : Set A} {a b : A} :
    suszkoCong Λ A F a b ↔
      ∀ (G : Set A), Λ.IsLogicFilter G → F ⊆ G → leibnizCong L A G a b := by
  simp

/-- Greatest-congruence property of `suszkoCong`: `c ≤ suszkoCong Λ A F` iff `c` is compatible with
every `Λ`-filter `G` on `A` containing `F`. -/
theorem le_suszkoCong_iff {c : L.Congruence A} {F : Set A} :
    c ≤ suszkoCong Λ A F ↔
      ∀ (G : Set A), Λ.IsLogicFilter G → F ⊆ G → c.IsCompatibleWith G := by
  simp only [suszkoCong_def, le_iInf_iff, le_leibnizCong_iff]

/-- Monotonicity of `suszkoCong Λ A` with respect to subset inclusion `F₁ ⊆ F₂`. -/
theorem suszkoCong_mono {F₁ F₂ : Set A} (h : F₁ ⊆ F₂) :
    suszkoCong Λ A F₁ ≤ suszkoCong Λ A F₂ :=
  le_suszkoCong_iff.mpr fun G hG hF₂G ↦ (le_suszkoCong_iff.mp le_rfl) G hG (h.trans hF₂G)

/-- The Suszko congruence of `Λ.filterGen X` coincides with `suszkoCong Λ A X`. -/
@[simp] theorem suszkoCong_filterGen_eq (X : Set A) :
    suszkoCong Λ A (Λ.filterGen X) = suszkoCong Λ A X := by
  ext a b
  simp only [suszkoCong_rel_iff_leibnizCong]
  exact forall₂_congr fun G hG ↦ imp_congr_left (Λ.filterGen_subset_iff hG)

/-- At `∅`, `suszkoCong Λ A ∅` is the infimum of `leibnizCong L A G` over all `Λ`-filters `G`. -/
theorem suszkoCong_empty_eq (Λ : L.VarSententialLogic Var) :
    suszkoCong Λ A (∅ : Set A) = ⨅ (G : Set A) (_ : Λ.IsLogicFilter G), leibnizCong L A G := by
  ext a b; simp

/-- Whenever `F` is a `Λ`-filter on `A`, `suszkoCong Λ A F ≤ leibnizCong L A F`. -/
theorem suszkoCong_le_leibnizCong {F : Set A} (hF : Λ.IsLogicFilter F) :
    suszkoCong Λ A F ≤ leibnizCong L A F :=
  fun _ _ hab ↦ suszkoCong_rel_iff_leibnizCong.mp hab F hF Set.Subset.rfl

/-- Whenever `F` is a `Λ`-filter on `A`, `suszkoCong Λ A F` is compatible with `F`. -/
theorem suszkoCong_isCompatibleWith {F : Set A} (hF : Λ.IsLogicFilter F) :
    (suszkoCong Λ A F).IsCompatibleWith F :=
  le_leibnizCong_iff.mp (suszkoCong_le_leibnizCong hF)

/-- If `F` is a `Λ`-filter with trivial Leibniz congruence `leibnizCong L A F = ⊥`, then
`suszkoCong Λ A F = ⊥`. -/
theorem suszkoCong_eq_bot_of_leibnizCong_eq_bot {F : Set A} (hF : Λ.IsLogicFilter F)
    (hbot : leibnizCong L A F = ⊥) : suszkoCong Λ A F = ⊥ :=
  eq_bot_iff.mpr ((suszkoCong_le_leibnizCong hF).trans_eq hbot)

end SuszkoAPI

end SuszkoCongruence

namespace LogicalMatrix

section ReductionAndQuotients

variable {L : Language.{u, v}}

/-- A logical matrix `M` is *Leibniz-reduced* when `leibnizCong L M M.designated = ⊥`. -/
def IsLeibnizReduced (M : L.LogicalMatrix.{u, v, w}) : Prop :=
  leibnizCong L M M.designated = ⊥

/-- Definitional equality for `LogicalMatrix.IsLeibnizReduced`. -/
theorem isLeibnizReduced_def (M : L.LogicalMatrix.{u, v, w}) :
    M.IsLeibnizReduced = (leibnizCong L M M.designated = ⊥) := by rfl

/-- Unfolding characterization for `LogicalMatrix.IsLeibnizReduced`. -/
@[grind =] theorem isLeibnizReduced_iff {M : L.LogicalMatrix.{u, v, w}} :
    M.IsLeibnizReduced ↔ leibnizCong L M M.designated = ⊥ := by rfl

/-- A logical matrix `M` is a *reduced matrix model* (Suszko-reduced model) of `Λ` when `M` is a
model of `Λ` and `suszkoCong Λ M M.designated = ⊥`. -/
def IsReducedModelOf (M : L.LogicalMatrix.{u, v, w}) {Var : Type uV}
    (Λ : L.VarSententialLogic Var) : Prop :=
  M.IsModelOf Λ ∧ suszkoCong Λ M M.designated = ⊥

/-- Definitional equality for `LogicalMatrix.IsReducedModelOf`. -/
theorem isReducedModelOf_def (M : L.LogicalMatrix.{u, v, w}) {Var : Type uV}
    (Λ : L.VarSententialLogic Var) :
    M.IsReducedModelOf Λ = (M.IsModelOf Λ ∧ suszkoCong Λ M M.designated = ⊥) := by rfl

/-- Unfolding characterization for `LogicalMatrix.IsReducedModelOf`. -/
@[grind =] theorem isReducedModelOf_iff {M : L.LogicalMatrix.{u, v, w}} {Var : Type uV}
    {Λ : L.VarSententialLogic Var} :
    M.IsReducedModelOf Λ ↔ M.IsModelOf Λ ∧ suszkoCong Λ M M.designated = ⊥ := by rfl

/-- Every reduced model of `Λ` is a matrix model of `Λ`. -/
theorem IsReducedModelOf.isModelOf {M : L.LogicalMatrix.{u, v, w}} {Var : Type uV}
    {Λ : L.VarSententialLogic Var} (h : M.IsReducedModelOf Λ) : M.IsModelOf Λ := h.1

/-- In any reduced model `M` of `Λ`, `suszkoCong Λ M M.designated = ⊥`. -/
theorem IsReducedModelOf.suszkoCong_eq_bot {M : L.LogicalMatrix.{u, v, w}} {Var : Type uV}
    {Λ : L.VarSententialLogic Var} (h : M.IsReducedModelOf Λ) :
    suszkoCong Λ M M.designated = ⊥ := h.2

/-- Every Leibniz-reduced matrix model of `Λ` is a Suszko-reduced model of `Λ`. -/
theorem IsModelOf.isReducedModelOf_of_isLeibnizReduced {M : L.LogicalMatrix.{u, v, w}}
    {Var : Type uV} {Λ : L.VarSententialLogic Var} (hM : M.IsModelOf Λ)
    (hL : M.IsLeibnizReduced) : M.IsReducedModelOf Λ :=
  ⟨hM, suszkoCong_eq_bot_of_leibnizCong_eq_bot hM hL⟩

/-- Quotient logical matrix `⟨M / c, M.designated / c⟩` of a logical matrix `M` modulo an
`L`-congruence `c : L.Congruence M`. -/
@[expose]
def quotient (M : L.LogicalMatrix.{u, v, w}) (c : L.Congruence M) : L.LogicalMatrix.{u, v, w} :=
  LogicalMatrix.of L c.Quotient (c.toQuotient '' M.designated)

/-- Definitional equality for `LogicalMatrix.quotient`. -/
theorem quotient_def (M : L.LogicalMatrix.{u, v, w}) (c : L.Congruence M) :
    M.quotient c = LogicalMatrix.of L c.Quotient (c.toQuotient '' M.designated) := rfl

@[simp] theorem coe_quotient (M : L.LogicalMatrix.{u, v, w}) (c : L.Congruence M) :
    (M.quotient c : Type w) = c.Quotient := rfl

@[simp, grind =] theorem designated_quotient (M : L.LogicalMatrix.{u, v, w})
    (c : L.Congruence M) : (M.quotient c).designated = c.toQuotient '' M.designated := rfl

/-- Quotient of a finite logical matrix modulo any congruence has a finite carrier. -/
instance instFiniteQuotient (M : L.LogicalMatrix.{u, v, w}) [Finite M] (c : L.Congruence M) :
    Finite (M.quotient c) :=
  Finite.of_surjective c.toQuotient c.toQuotient_surjective

/-- When `c` is compatible with `M.designated`, `c.toQuotient x` is designated in `M.quotient c`
if and only if `x` is designated in `M`. -/
theorem toQuotient_mem_quotient_designated_iff {M : L.LogicalMatrix.{u, v, w}}
    {c : L.Congruence M} (hc : c.IsCompatibleWith M.designated) {x : M} :
    c.toQuotient x ∈ (M.quotient c).designated ↔ x ∈ M.designated :=
  hc.toQuotient_mem_image_iff

/-- **Compatible Quotient Consequence Invariance**: if `c` is compatible with `M.designated`, then
`M.quotient c` and `M` validate the exact same matrix consequences over every variable type `Var`.
-/
theorem entails_quotient_iff {M : L.LogicalMatrix.{u, v, w}} {c : L.Congruence M}
    (hc : c.IsCompatibleWith M.designated) {Var : Type uV} {Γ : Set (L.Term Var)}
    {φ : L.Term Var} :
    (M.quotient c).Entails Γ φ ↔ M.Entails Γ φ := by
  rw [quotient_def, entails_iff, entails_iff]
  change (∀ v : Var → c.Quotient,
      (∀ γ ∈ Γ, γ.realize v ∈ c.toQuotient '' M.designated) →
        φ.realize v ∈ c.toQuotient '' M.designated) ↔
    ∀ v : Var → M, (∀ γ ∈ Γ, γ.realize v ∈ M.designated) → φ.realize v ∈ M.designated
  refine ⟨fun hq v hv ↦ ?_, fun hM u hu ↦ ?_⟩
  · have hv' : ∀ γ ∈ Γ, γ.realize (c.quotMk ∘ v) ∈ c.toQuotient '' M.designated := fun γ hγ ↦ by
      rw [c.realize_term_quotMk, c.coe_quotMk, hc.toQuotient_mem_image_iff]
      exact hv γ hγ
    have hφ := hq (c.quotMk ∘ v) hv'
    rwa [c.realize_term_quotMk, c.coe_quotMk, hc.toQuotient_mem_image_iff] at hφ
  · choose v hv using fun x ↦ c.quotMk_surjective (u x)
    have hvu : c.quotMk ∘ v = u := funext hv
    have hv' : ∀ γ ∈ Γ, γ.realize v ∈ M.designated := fun γ hγ ↦ by
      rw [← hc.toQuotient_mem_image_iff, ← c.coe_quotMk, ← c.realize_term_quotMk, hvu]
      exact hu γ hγ
    rw [← hvu, c.realize_term_quotMk, c.coe_quotMk, hc.toQuotient_mem_image_iff]
    exact hM v hv'

/-- If `c` is compatible with `M.designated`, `(M.quotient c).logic Var = M.logic Var`. -/
theorem logic_quotient_eq {M : L.LogicalMatrix.{u, v, w}} {c : L.Congruence M}
    (hc : c.IsCompatibleWith M.designated) (Var : Type uV) :
    (M.quotient c).logic Var = M.logic Var :=
  VarSententialLogic.ext_entails fun _ _ ↦ entails_quotient_iff hc

/-- If `c` is compatible with `M.designated`, `M.quotient c` is a model of `Λ` iff `M` is. -/
theorem isModelOf_quotient_iff {M : L.LogicalMatrix.{u, v, w}} {c : L.Congruence M}
    (hc : c.IsCompatibleWith M.designated) {Var : Type uV} {Λ : L.VarSententialLogic Var} :
    (M.quotient c).IsModelOf Λ ↔ M.IsModelOf Λ :=
  forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ entails_quotient_iff hc

/-- The *Suszko quotient matrix* `M / Ω̃_Λ^M M.designated` of `M` relative to `Λ`. -/
def suszkoQuotient (M : L.LogicalMatrix.{u, v, w}) {Var : Type uV}
    (Λ : L.VarSententialLogic Var) : L.LogicalMatrix.{u, v, w} :=
  M.quotient (suszkoCong Λ M M.designated)

/-- Definitional equality for `LogicalMatrix.suszkoQuotient`. -/
theorem suszkoQuotient_def (M : L.LogicalMatrix.{u, v, w}) {Var : Type uV}
    (Λ : L.VarSententialLogic Var) :
    M.suszkoQuotient Λ = M.quotient (suszkoCong Λ M M.designated) := by rfl

/-- The Suszko quotient of a finite matrix has a finite carrier. -/
instance instFiniteSuszkoQuotient (M : L.LogicalMatrix.{u, v, w}) [Finite M] {Var : Type uV}
    (Λ : L.VarSententialLogic Var) : Finite (M.suszkoQuotient Λ) :=
  M.instFiniteQuotient (suszkoCong Λ M M.designated)

/-- **Suszko Quotient Consequence Invariance**: for any matrix model `M` of `Λ`, `M.suszkoQuotient
Λ` has the exact same matrix consequence relation on `L.Term Var` as `M`. -/
theorem entails_suszkoQuotient_iff {M : L.LogicalMatrix.{u, v, w}} {Var : Type uV}
    {Λ : L.VarSententialLogic Var} (hM : M.IsModelOf Λ) {Γ : Set (L.Term Var)} {φ : L.Term Var} :
    (M.suszkoQuotient Λ).Entails Γ φ ↔ M.Entails Γ φ :=
  entails_quotient_iff (suszkoCong_isCompatibleWith hM)

/-- For any matrix model `M` of `Λ`, `M.suszkoQuotient Λ` is characteristic for `Λ` iff `M` is. -/
theorem suszkoQuotient_isCharacteristicFor_iff {M : L.LogicalMatrix.{u, v, w}} {Var : Type uV}
    {Λ : L.VarSententialLogic Var} (hM : M.IsModelOf Λ) :
    (M.suszkoQuotient Λ).IsCharacteristicFor Λ ↔ M.IsCharacteristicFor Λ :=
  forall₂_congr fun _ _ ↦ iff_congr Iff.rfl (entails_suszkoQuotient_iff hM)

/-- **Suszko Reduction Theorem**: for any matrix model `M` of `Λ`, the Suszko quotient
`M.suszkoQuotient Λ` is a reduced matrix model of `Λ`. -/
theorem suszkoQuotient_isReducedModelOf {M : L.LogicalMatrix.{u, v, w}} {Var : Type uV}
    {Λ : L.VarSententialLogic Var} (hM : M.IsModelOf Λ) :
    (M.suszkoQuotient Λ).IsReducedModelOf Λ := by
  let c := suszkoCong Λ M M.designated
  have hc : c.IsCompatibleWith M.designated := suszkoCong_isCompatibleWith hM
  rw [suszkoQuotient_def, isReducedModelOf_iff]
  refine ⟨(isModelOf_quotient_iff hc).mpr hM, ?_⟩
  change suszkoCong Λ c.Quotient (c.toQuotient '' M.designated) = ⊥
  refine eq_bot_iff.mpr fun q₁ q₂ hq ↦ ?_
  induction q₁ using Congruence.induction_on with | h a
  induction q₂ using Congruence.induction_on with | h b
  rw [Congruence.bot_rel, Congruence.toQuotient_eq_iff]
  refine suszkoCong_rel_iff_leibnizCong.mpr fun G hG hFG ↦ ?_
  have hcG : c.IsCompatibleWith G := (le_suszkoCong_iff.mp le_rfl) G hG hFG
  have hG_filt : Λ.IsLogicFilter (c.toQuotient '' G) :=
    (VarSententialLogic.isLogicFilter_def Λ (c.toQuotient '' G)).symm ▸
      (isModelOf_quotient_iff (M := LogicalMatrix.of L M G) hcG).mpr hG
  have hqG : leibnizCong L c.Quotient (c.toQuotient '' G) (c.toQuotient a) (c.toQuotient b) :=
    suszkoCong_rel_iff_leibnizCong.mp hq (c.toQuotient '' G) hG_filt (Set.image_mono hFG)
  have hpre : c.quotMk ⁻¹' (c.toQuotient '' G) = G := by
    rw [c.coe_quotMk, ← Congruence.isCompatibleWith_iff_preimage_toQuotient_image]
    exact hcG
  have hpull := leibnizCong_preimage_of_surjective c.quotMk_surjective (c.toQuotient '' G)
  rw [hpre] at hpull
  rw [hpull]
  exact hqG

end ReductionAndQuotients

end LogicalMatrix

namespace VarSententialLogic

section NValuedAndAlgClass

variable {L : Language.{u, v}} {Var : Type uV}

/-- A sentential logic `Λ` is *`n`-valued* at carrier universe `w` if `Λ` admits a finite
characteristic reduced matrix model of cardinality `n` in universe `w` and every finite
characteristic reduced matrix model of `Λ` in universe `w` has cardinality at least `n`. -/
def IsNValuedAt (Λ : L.VarSententialLogic.{u, v, uV} Var) (n : ℕ) : Prop :=
  (∃ M : L.LogicalMatrix.{u, v, w},
      Finite M ∧ M.IsCharacteristicFor Λ ∧ M.IsReducedModelOf Λ ∧ Nat.card M = n) ∧
    ∀ (M : L.LogicalMatrix.{u, v, w}),
      Finite M → M.IsCharacteristicFor Λ → M.IsReducedModelOf Λ → n ≤ Nat.card M

/-- Definitional equality for `VarSententialLogic.IsNValuedAt`. -/
theorem isNValuedAt_def (Λ : L.VarSententialLogic.{u, v, uV} Var) (n : ℕ) :
    Λ.IsNValuedAt.{u, v, uV, w} n =
      ((∃ M : L.LogicalMatrix.{u, v, w},
          Finite M ∧ M.IsCharacteristicFor Λ ∧ M.IsReducedModelOf Λ ∧ Nat.card M = n) ∧
        ∀ (M : L.LogicalMatrix.{u, v, w}),
          Finite M → M.IsCharacteristicFor Λ → M.IsReducedModelOf Λ → n ≤ Nat.card M) := by rfl

/-- Unfolding characterization for `VarSententialLogic.IsNValuedAt`. -/
@[grind =] theorem isNValuedAt_iff {Λ : L.VarSententialLogic.{u, v, uV} Var} {n : ℕ} :
    Λ.IsNValuedAt.{u, v, uV, w} n ↔
      (∃ M : L.LogicalMatrix.{u, v, w},
          Finite M ∧ M.IsCharacteristicFor Λ ∧ M.IsReducedModelOf Λ ∧ Nat.card M = n) ∧
        ∀ (M : L.LogicalMatrix.{u, v, w}),
          Finite M → M.IsCharacteristicFor Λ → M.IsReducedModelOf Λ → n ≤ Nat.card M := by rfl

/-- Uniqueness of the truth-value count `n` when `Λ` is `n`-valued at universe `w`. -/
theorem IsNValuedAt.unique {Λ : L.VarSententialLogic.{u, v, uV} Var} {n m : ℕ}
    (hn : Λ.IsNValuedAt.{u, v, uV, w} n) (hm : Λ.IsNValuedAt.{u, v, uV, w} m) : n = m := by
  rcases hn with ⟨⟨M₁, hF₁, hC₁, hR₁, hcard₁⟩, hle₁⟩
  rcases hm with ⟨⟨M₂, hF₂, hC₂, hR₂, hcard₂⟩, hle₂⟩
  exact le_antisymm (hcard₂ ▸ hle₁ M₂ hF₂ hC₂ hR₂) (hcard₁ ▸ hle₂ M₁ hF₁ hC₁ hR₁)

/-- **Unreduced Characteristic Matrix Cardinality Bound**: if `Λ` is `n`-valued at universe `w`,
then *every* finite characteristic matrix `M` for `Λ` in universe `w` (even without assuming `M` is
reduced) satisfies `n ≤ Nat.card M`, via Suszko quotient reduction. -/
theorem IsNValuedAt.le_card_of_isCharacteristicFor {Λ : L.VarSententialLogic.{u, v, uV} Var} {n : ℕ}
    (hn : Λ.IsNValuedAt.{u, v, uV, w} n) (M : L.LogicalMatrix.{u, v, w}) [Finite M]
    (hchar : M.IsCharacteristicFor Λ) : n ≤ Nat.card M := by
  have hM : M.IsModelOf Λ := hchar.isModelOf
  have hQ_char : (M.suszkoQuotient Λ).IsCharacteristicFor Λ :=
    (M.suszkoQuotient_isCharacteristicFor_iff hM).mpr hchar
  have hQ_red : (M.suszkoQuotient Λ).IsReducedModelOf Λ := M.suszkoQuotient_isReducedModelOf hM
  have hle₁ : n ≤ Nat.card (M.suszkoQuotient Λ) :=
    hn.2 (M.suszkoQuotient Λ) inferInstance hQ_char hQ_red
  have hle₂ : Nat.card (M.suszkoQuotient Λ) ≤ Nat.card M :=
    Nat.card_le_card_of_surjective _ (suszkoCong Λ M M.designated).toQuotient_surjective
  exact hle₁.trans hle₂

/-- The *algebraic counterpart* `Alg(Λ)` of a sentential logic `Λ` at carrier universe `w`,
consisting of all bundled `L`-structures `A` carrying a designated subset `F` for which `⟨A, F⟩` is
a reduced matrix model of `Λ`. -/
def algClass (Λ : L.VarSententialLogic.{u, v, uV} Var) : Set (Bundled.{w} L.Structure) :=
  {A : Bundled.{w} L.Structure | ∃ F : Set A, (LogicalMatrix.of L A F).IsReducedModelOf Λ}

/-- Definitional equality for `VarSententialLogic.algClass`. -/
theorem algClass_def (Λ : L.VarSententialLogic.{u, v, uV} Var) :
    Λ.algClass.{u, v, uV, w} =
      {A : Bundled.{w} L.Structure | ∃ F : Set A, (LogicalMatrix.of L A F).IsReducedModelOf Λ} :=
  by rfl

/-- Membership characterization for `VarSententialLogic.algClass`. -/
@[simp, grind =] theorem mem_algClass_iff {Λ : L.VarSententialLogic.{u, v, uV} Var}
    {A : Bundled.{w} L.Structure} :
    A ∈ Λ.algClass.{u, v, uV, w} ↔
      ∃ F : Set A, (LogicalMatrix.of L A F).IsReducedModelOf Λ := by rfl

/-- `A ∈ Λ.algClass` iff the infimum of `leibnizCong L A G` over all `Λ`-filters `G` on `A` equals
`⊥` (witnessed by the least `Λ`-filter `Λ.filterGen ∅`). -/
theorem mem_algClass_iff_iInf_leibnizCong_eq_bot {Λ : L.VarSententialLogic.{u, v, uV} Var}
    {A : Bundled.{w} L.Structure} :
    A ∈ Λ.algClass.{u, v, uV, w} ↔
      (⨅ (G : Set A) (_ : Λ.IsLogicFilter G), leibnizCong L A G) = ⊥ := by
  rw [mem_algClass_iff, ← suszkoCong_empty_eq (A := A) Λ]
  refine ⟨fun ⟨F, _, hbot⟩ ↦ eq_bot_iff.mpr ((suszkoCong_mono (Set.empty_subset F)).trans_eq hbot),
    fun hbot ↦ ⟨Λ.filterGen ∅, Λ.isLogicFilter_filterGen ∅, ?_⟩⟩
  change suszkoCong Λ A (Λ.filterGen ∅) = ⊥
  rw [suszkoCong_filterGen_eq, hbot]

end NValuedAndAlgClass

end VarSententialLogic

/-! ### Class Operators `classI`, `classPs`, `classISP`, and Closure of `algClass` -/

section ClassOperators

variable {L : Language.{u, v}}

/-- Isomorphic-copy class operator `I(K)`: bundled `L`-structures admitting an `L`-isomorphism to
some `A ∈ K`. -/
def classI (K : Set (Bundled.{w} L.Structure)) : Set (Bundled.{w} L.Structure) :=
  {B : Bundled.{w} L.Structure | ∃ A ∈ K, Nonempty (B ≃[L] A)}

/-- Definitional equality for `classI`. -/
theorem classI_def (K : Set (Bundled.{w} L.Structure)) :
    classI K = {B : Bundled.{w} L.Structure | ∃ A ∈ K, Nonempty (B ≃[L] A)} := by rfl

/-- Membership characterization of `classI K` via `L`-isomorphisms to members of `K`. -/
@[simp, grind =] theorem mem_classI_iff {K : Set (Bundled.{w} L.Structure)}
    {B : Bundled.{w} L.Structure} :
    B ∈ classI K ↔ ∃ A ∈ K, Nonempty (B ≃[L] A) := by rfl

/-- The isomorphic-copy closure of the empty class is empty. -/
@[simp] theorem classI_empty : classI (∅ : Set (Bundled.{w} L.Structure)) = ∅ := by ext; simp

/-- `classI` is extensive: `K ⊆ classI K`. -/
theorem subset_classI (K : Set (Bundled.{w} L.Structure)) : K ⊆ classI K :=
  fun A hA ↦ ⟨A, hA, ⟨Equiv.refl L A⟩⟩

/-- `classI` is monotone with respect to class inclusion. -/
theorem classI_mono {K₁ K₂ : Set (Bundled.{w} L.Structure)} (h : K₁ ⊆ K₂) :
    classI K₁ ⊆ classI K₂ := fun _ ⟨A, hA, e⟩ ↦ ⟨A, h hA, e⟩

/-- `classI` is idempotent: `I(I(K)) = I(K)`. -/
@[simp] theorem classI_idem (K : Set (Bundled.{w} L.Structure)) :
    classI (classI K) = classI K :=
  Set.Subset.antisymm (fun _ ⟨_, ⟨A, hA, ⟨e₁⟩⟩, ⟨e₂⟩⟩ ↦ ⟨A, hA, ⟨e₁.comp e₂⟩⟩) (subset_classI _)

/-- `classS K` absorbs `classI` on the left: `I(S(K)) = S(K)`. -/
@[simp] theorem classI_classS (K : Set (Bundled.{w} L.Structure)) :
    classI (classS K) = classS K :=
  Set.Subset.antisymm (fun _ ⟨_, hA, ⟨e⟩⟩ ↦ mem_classS_of_equiv hA e.symm) (subset_classI _)

/-- `classP K` absorbs `classI` on the left: `I(P(K)) = P(K)`. -/
@[simp] theorem classI_classP (K : Set (Bundled.{w} L.Structure)) :
    classI (classP K) = classP K :=
  Set.Subset.antisymm (fun _ ⟨_, hA, ⟨e⟩⟩ ↦ mem_classP_of_equiv hA e.symm) (subset_classI _)

/-- `classH K` absorbs `classI` on the left: `I(H(K)) = H(K)`. -/
@[simp] theorem classI_classH (K : Set (Bundled.{w} L.Structure)) :
    classI (classH K) = classH K :=
  Set.Subset.antisymm (fun _ ⟨_, hA, ⟨e⟩⟩ ↦ mem_classH_of_equiv hA e.symm) (subset_classI _)

/-- Subdirect-product class operator `P_S(K)`: bundled `L`-structures admitting a subdirect
`L`-embedding into an indexed direct product of members of `K` in universe `w`. -/
def classPs (K : Set (Bundled.{w} L.Structure)) : Set (Bundled.{w} L.Structure) :=
  {B : Bundled.{w} L.Structure | ∃ (ι : Type w) (N : ι → Bundled.{w} L.Structure),
    (∀ i, N i ∈ K) ∧ ∃ e : B ↪[L] ∀ i, N i, e.IsSubdirect}

/-- Definitional equality for `classPs`. -/
theorem classPs_def (K : Set (Bundled.{w} L.Structure)) :
    classPs K = {B : Bundled.{w} L.Structure | ∃ (ι : Type w) (N : ι → Bundled.{w} L.Structure),
      (∀ i, N i ∈ K) ∧ ∃ e : B ↪[L] ∀ i, N i, e.IsSubdirect} := by rfl

/-- Membership characterization for `classPs K`. -/
@[simp, grind =] theorem mem_classPs_iff {K : Set (Bundled.{w} L.Structure)}
    {B : Bundled.{w} L.Structure} :
    B ∈ classPs K ↔ ∃ (ι : Type w) (N : ι → Bundled.{w} L.Structure),
      (∀ i, N i ∈ K) ∧ ∃ e : B ↪[L] ∀ i, N i, e.IsSubdirect := by rfl

/-- `classPs` is extensive: `K ⊆ classPs K`. -/
theorem subset_classPs (K : Set (Bundled.{w} L.Structure)) : K ⊆ classPs K := fun A hA ↦
  ⟨PUnit.{w + 1}, fun _ ↦ A, fun _ ↦ hA,
    (Equiv.piUnique fun _ : PUnit.{w + 1} ↦ (A : Type w)).symm.toEmbedding, fun _ a ↦ ⟨a, rfl⟩⟩

/-- The one-element terminal structure `PUnit` belongs to `classPs K` for every `K` via `PEmpty`. -/
theorem punit_mem_classPs (K : Set (Bundled.{w} L.Structure)) :
    Bundled.of (c := L.Structure) PUnit.{w + 1} ∈ classPs K := by
  let fam : PEmpty.{w + 1} → Bundled.{w} L.Structure := PEmpty.elim
  exact ⟨PEmpty.{w + 1}, fam, fun i ↦ PEmpty.elim i,
    (Equiv.piEmpty fun i : PEmpty.{w + 1} ↦ (fam i : Type w)).symm.toEmbedding,
    fun i ↦ PEmpty.elim i⟩

/-- Quasivariety-generation operator `ISP(K) := I(S(P(K)))` on classes of bundled `L`-structures. -/
def classISP (K : Set (Bundled.{w} L.Structure)) : Set (Bundled.{w} L.Structure) :=
  classI (classS (classP K))

/-- Definitional equality for `classISP`. -/
theorem classISP_def (K : Set (Bundled.{w} L.Structure)) :
    classISP K = classI (classS (classP K)) := by rfl

/-- Operator simplification `ISP(K) = S(P(K))` since `classS` already closes under isomorphisms. -/
theorem classISP_eq_classS_classP (K : Set (Bundled.{w} L.Structure)) :
    classISP K = classS (classP K) := classI_classS (classP K)

/-- Unfolding characterization for `B ∈ classISP K`. -/
@[grind =] theorem mem_classISP_iff {K : Set (Bundled.{w} L.Structure)}
    {B : Bundled.{w} L.Structure} :
    B ∈ classISP K ↔ B ∈ classI (classS (classP K)) := by rfl

/-- `classISP` is extensive: `K ⊆ classISP K`. -/
theorem subset_classISP (K : Set (Bundled.{w} L.Structure)) : K ⊆ classISP K :=
  (subset_classP K).trans ((subset_classS _).trans (subset_classI _))

/-- `classISP` is monotone with respect to class inclusion. -/
theorem classISP_mono {K₁ K₂ : Set (Bundled.{w} L.Structure)} (h : K₁ ⊆ K₂) :
    classISP K₁ ⊆ classISP K₂ := classI_mono (classS_mono (classP_mono h))

/-- Every subdirect product of members of `K` belongs to `classISP K`. -/
theorem classPs_subset_classISP (K : Set (Bundled.{w} L.Structure)) :
    classPs K ⊆ classISP K := by
  rw [classISP_eq_classS_classP]
  rintro B ⟨ι, N, hN, e, _⟩
  exact ⟨Bundled.of (c := L.Structure) (∀ i, N i), pi_mem_classP hN, ⟨e⟩⟩

/-- `classISP K` is closed under `classI`. -/
@[simp] theorem classI_classISP (K : Set (Bundled.{w} L.Structure)) :
    classI (classISP K) = classISP K := classI_idem _

/-- `classISP K` is closed under `classS`. -/
@[simp] theorem classS_classISP (K : Set (Bundled.{w} L.Structure)) :
    classS (classISP K) = classISP K := by rw [classISP_eq_classS_classP, classS_idem]

/-- `classISP K` is closed under `classP`. -/
@[simp] theorem classP_classISP (K : Set (Bundled.{w} L.Structure)) :
    classP (classISP K) = classISP K := by
  rw [classISP_eq_classS_classP]
  exact Set.Subset.antisymm
    ((classP_classS_subset (classP K)).trans_eq (congrArg classS (classP_idem K)))
    (subset_classP _)

/-- `classISP` is idempotent: `ISP(ISP(K)) = ISP(K)`. -/
@[simp] theorem classISP_idem (K : Set (Bundled.{w} L.Structure)) :
    classISP (classISP K) = classISP K := by
  rw [classISP_def, classP_classISP, classS_classISP, classI_classISP]

/-- Embedding characterization of `B ∈ classISP {A}` via `L`-embeddings into powers `ι → A`. -/
theorem mem_classISP_singleton_iff_embedding {A B : Bundled.{w} L.Structure} :
    B ∈ classISP {A} ↔ ∃ ι : Type w, Nonempty (B ↪[L] (ι → A)) := by
  rw [classISP_eq_classS_classP]
  refine ⟨?_, fun ⟨ι, ⟨e⟩⟩ ↦ ⟨Bundled.of (c := L.Structure) (ι → A),
    pi_mem_classP (A := fun _ : ι ↦ A) (fun _ ↦ Set.mem_singleton A), ⟨e⟩⟩⟩
  rintro ⟨P, ⟨ι, fam, hfam, ⟨eP⟩⟩, ⟨eB⟩⟩
  have hEquiv : ∀ i : ι, fam i ≃[L] A := fun i ↦
    (Set.mem_singleton_iff.mp (hfam i)) ▸ Equiv.refl L (fam i)
  exact ⟨ι, ⟨(Equiv.piCongrRight hEquiv).toEmbedding.comp (eP.toEmbedding.comp eB)⟩⟩

/-- Strict-substructure characterization of `B ∈ classISP {A}` (`I(S_str(P({A})))`): `B` is
`L`-isomorphic to an `L`-substructure `C` of an indexed power `ι → A`. -/
theorem mem_classISP_singleton_iff {A B : Bundled.{w} L.Structure} :
    B ∈ classISP {A} ↔ ∃ (ι : Type w) (C : L.Substructure (ι → A)), Nonempty (B ≃[L] C) := by
  rw [mem_classISP_singleton_iff_embedding]
  exact ⟨fun ⟨ι, ⟨e⟩⟩ ↦ ⟨ι, e.toHom.range, ⟨e.equivRange⟩⟩,
    fun ⟨ι, C, ⟨e⟩⟩ ↦ ⟨ι, ⟨C.subtype.comp e.toEmbedding⟩⟩⟩

/-- **Subdirect Closure of `algClass`**: if `e : B ↪[L] ∀ i, N i` is a subdirect `L`-embedding
(over any index type `ι`) and every factor `N i` belongs to `Λ.algClass`, then `B ∈ Λ.algClass`. -/
theorem mem_algClass_of_isSubdirect {Var : Type uV} {Λ : L.VarSententialLogic Var} {ι : Type*}
    {N : ι → Bundled.{w} L.Structure} {B : Bundled.{w} L.Structure}
    {e : B ↪[L] ∀ i, N i} (he : e.IsSubdirect)
    (hN : ∀ i, N i ∈ Λ.algClass.{u, v, uV, w}) :
    B ∈ Λ.algClass.{u, v, uV, w} := by
  choose F hF using fun i ↦ VarSententialLogic.mem_algClass_iff.mp (hN i)
  let p : ∀ i, B →[L] N i := fun i ↦ (Hom.proj L (fun j ↦ (N j : Type w)) i).comp e.toHom
  let FB : Set B := ⋂ i, p i ⁻¹' F i
  have hFi : ∀ i, Λ.IsLogicFilter (F i) := fun i ↦
    (VarSententialLogic.isLogicFilter_def Λ (F i)).symm ▸ (hF i).isModelOf
  have hFB_filt : Λ.IsLogicFilter FB :=
    VarSententialLogic.isLogicFilter_iInter fun i ↦ (hFi i).preimage_hom (p i)
  have hFB_mod : (LogicalMatrix.of L B FB).IsModelOf Λ :=
    (VarSententialLogic.isLogicFilter_def Λ FB) ▸ hFB_filt
  refine VarSententialLogic.mem_algClass_iff.mpr ⟨FB, LogicalMatrix.isReducedModelOf_iff.mpr
    ⟨hFB_mod, ?_⟩⟩
  change suszkoCong Λ B FB = ⊥
  refine eq_bot_iff.mpr fun b₁ b₂ hb ↦ ?_
  rw [Congruence.bot_rel]
  refine e.injective (funext fun i ↦ ?_)
  change p i b₁ = p i b₂
  have hbot_i : suszkoCong Λ (N i) (F i) = ⊥ := (hF i).suszkoCong_eq_bot
  rw [← Congruence.bot_rel (L := L), ← hbot_i]
  refine suszkoCong_rel_iff_leibnizCong.mpr fun H hH hFiH ↦ ?_
  have hpre_filt : Λ.IsLogicFilter (p i ⁻¹' H) := hH.preimage_hom (p i)
  have hFB_sub : FB ⊆ p i ⁻¹' H :=
    (Set.iInter_subset (fun j ↦ p j ⁻¹' F j) i).trans (Set.preimage_mono hFiH)
  have hbH : leibnizCong L B (p i ⁻¹' H) b₁ b₂ :=
    suszkoCong_rel_iff_leibnizCong.mp hb (p i ⁻¹' H) hpre_filt hFB_sub
  rwa [leibnizCong_preimage_of_surjective (he.surjective_proj i) H] at hbH

/-- **Isomorphism Closure of `algClass`**: `classI Λ.algClass = Λ.algClass`. -/
@[simp] theorem classI_algClass {Var : Type uV} (Λ : L.VarSententialLogic.{u, v, uV} Var) :
    classI Λ.algClass.{u, v, uV, w} = Λ.algClass.{u, v, uV, w} := by
  refine Set.Subset.antisymm ?_ (subset_classI _)
  rintro B ⟨A, hA, ⟨e⟩⟩
  let fam : PUnit.{w + 1} → Bundled.{w} L.Structure := fun _ ↦ A
  let eProd : B ↪[L] ∀ i : PUnit.{w + 1}, fam i :=
    (Equiv.piUnique fun _ : PUnit.{w + 1} ↦ (A : Type w)).symm.toEmbedding.comp e.toEmbedding
  have hSub : eProd.IsSubdirect := fun _ a ↦ ⟨e.symm a, by simp [eProd]⟩
  exact mem_algClass_of_isSubdirect hSub fun _ ↦ hA

/-- **Subdirect-Product Operator Identity on `algClass`**: `classPs Λ.algClass = Λ.algClass`. -/
@[simp] theorem classPs_algClass {Var : Type uV} (Λ : L.VarSententialLogic.{u, v, uV} Var) :
    classPs Λ.algClass.{u, v, uV, w} = Λ.algClass.{u, v, uV, w} :=
  Set.Subset.antisymm
    (fun _ ⟨_, _, hN, _, he⟩ ↦ mem_algClass_of_isSubdirect he hN)
    (subset_classPs _)

end ClassOperators

/-! ### Burris–Sankappanavar Kernel-Intersection Criterion -/

private lemma exists_univ_indexed_ker_eq_bot_of_nontrivial {L : Language.{u, v}}
    {A B : Bundled.{w} L.Structure} [Nontrivial A]
    (hsep : ∀ ⦃a b : A⦄, a ≠ b → ∃ h : A →[L] B, h a ≠ h b) :
    ∃ h : ↥(Set.univ : Set A) → (A →[L] B), (⨅ i, Congruence.ker (h i)) = ⊥ := by
  classical
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne A
  obtain ⟨g₀, _⟩ := hsep hxy₀
  by_cases hfin : Finite A
  · have : Fintype A := Fintype.ofFinite A
    suffices hstep : ∀ (k : ℕ) (r : ℕ) (g : Fin r → (A →[L] B)),
        k = Fintype.card A - Nat.card (⨅ j, Congruence.ker (g j)).Quotient →
        r + 1 ≤ Nat.card (⨅ j, Congruence.ker (g j)).Quotient →
        ∃ (r' : ℕ) (g' : Fin r' → (A →[L] B)),
          r' < Fintype.card A ∧ (⨅ j, Congruence.ker (g' j)) = ⊥ by
      have hc0_ne : Nonempty (⨅ j : Fin 0, Congruence.ker (Fin.elim0 j : A →[L] B)).Quotient :=
        ⟨Congruence.toQuotient _ x₀⟩
      have hc0_fin : Finite (⨅ j : Fin 0, Congruence.ker (Fin.elim0 j : A →[L] B)).Quotient :=
        Finite.of_surjective _ (Congruence.toQuotient_surjective _)
      obtain ⟨r, g, hr_lt, hbot⟩ := hstep _ 0 Fin.elim0 rfl (Nat.succ_le_of_lt Nat.card_pos)
      let eA : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
      let emb : Fin r ↪ A := ⟨fun j ↦ eA ⟨j.val, Nat.lt_trans j.isLt hr_lt⟩,
        fun _ _ h ↦ Fin.ext (Fin.mk.inj (eA.injective h))⟩
      let h : ↥(Set.univ : Set A) → (A →[L] B) := fun x ↦
        if hx : ∃ j : Fin r, emb j = x.val then g (Classical.choose hx) else g₀
      have hh_emb : ∀ j : Fin r, h ⟨emb j, Set.mem_univ _⟩ = g j := fun j ↦ by
        dsimp only [h]; split_ifs with hx
        · exact congrArg g (emb.injective (Classical.choose_spec hx))
        · exact False.elim (hx ⟨j, rfl⟩)
      refine ⟨h, eq_bot_iff.mpr ((le_trans (fun a b hab ↦ ?_) le_rfl).trans_eq hbot)⟩
      refine Congruence.iInf_rel.mpr fun j ↦ ?_
      have hmem := Congruence.iInf_rel.mp hab ⟨emb j, Set.mem_univ _⟩
      rwa [hh_emb j] at hmem
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro r g hk hr_le
      let c : L.Congruence A := ⨅ j, Congruence.ker (g j)
      change k = Fintype.card A - Nat.card c.Quotient at hk
      change r + 1 ≤ Nat.card c.Quotient at hr_le
      have hc_fin : Finite c.Quotient := Finite.of_surjective _ c.toQuotient_surjective
      have hc_ub : Nat.card c.Quotient ≤ Fintype.card A := by
        rw [← Nat.card_eq_fintype_card]
        exact Nat.card_le_card_of_surjective _ c.toQuotient_surjective
      by_cases hc : c = ⊥
      · exact ⟨r, g, by omega, hc⟩
      · have hex : ∃ p : A × A, c p.1 p.2 ∧ p.1 ≠ p.2 := by
          by_contra hno; push Not at hno
          exact hc (eq_bot_iff.mpr fun x y hxy ↦ Congruence.bot_rel.mpr (hno (x, y) hxy))
        rcases hex with ⟨⟨u, v⟩, huv_c, huv_ne⟩
        rcases hsep huv_ne with ⟨g_uv, hguv⟩
        let g' : Fin (r + 1) → (A →[L] B) := Fin.snoc g g_uv
        let c' : L.Congruence A := ⨅ j, Congruence.ker (g' j)
        have hc'_eq : c' = c ⊓ Congruence.ker g_uv := by
          ext x y
          simp only [c', c, Congruence.iInf_rel, Congruence.inf_rel, Congruence.ker_rel, g']
          exact ⟨fun h ↦ ⟨fun j ↦ by simpa using h j.castSucc, by simpa using h (Fin.last r)⟩,
            fun ⟨h₁, h₂⟩ j ↦ Fin.lastCases (by simpa using h₂) (fun i ↦ by simpa using h₁ i) j⟩
        have hle : c' ≤ c := hc'_eq ▸ inf_le_left
        let π : c'.Quotient →[L] c.Quotient := c'.lift c.quotMk (hle.trans_eq c.ker_quotMk.symm)
        have hπ_surj : Function.Surjective π :=
          (Congruence.surjective_lift_iff _).mpr c.quotMk_surjective
        have hc'_fin : Finite c'.Quotient := Finite.of_surjective _ c'.toQuotient_surjective
        have hc'_ub : Nat.card c'.Quotient ≤ Fintype.card A := by
          rw [← Nat.card_eq_fintype_card]
          exact Nat.card_le_card_of_surjective _ c'.toQuotient_surjective
        have hlt_card : Nat.card c.Quotient < Nat.card c'.Quotient := by
          refine lt_of_le_of_ne (Nat.card_le_card_of_surjective π hπ_surj) fun hEq ↦ ?_
          let _ : Fintype c.Quotient := Fintype.ofFinite c.Quotient
          let _ : Fintype c'.Quotient := Fintype.ofFinite c'.Quotient
          have hcard_eq : Fintype.card c'.Quotient = Fintype.card c.Quotient := by
            rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hEq]
          let eqv : c'.Quotient ≃ c.Quotient :=
            (hcard_eq ▸ Fintype.equivFin c'.Quotient).trans (Fintype.equivFin c.Quotient).symm
          have hbij_comp : Function.Bijective (π ∘ eqv.symm) :=
            Finite.surjective_iff_bijective.mp (hπ_surj.comp eqv.symm.surjective)
          have hinj : Function.Injective π := by
            intro q₁ q₂ hq
            have hq' : (π ∘ eqv.symm) (eqv q₁) = (π ∘ eqv.symm) (eqv q₂) := by simp [hq]
            exact eqv.injective (hbij_comp.1 hq')
          have hπ_eq : π (c'.toQuotient u) = π (c'.toQuotient v) :=
            Congruence.quotMk_eq_iff.mpr huv_c
          have huv_c' : c' u v := Congruence.toQuotient_eq_iff.mp (hinj hπ_eq)
          rw [hc'_eq, Congruence.inf_rel, Congruence.ker_rel] at huv_c'
          exact hguv huv_c'.2
        have hr'_le : (r + 1) + 1 ≤ Nat.card (⨅ j, Congruence.ker (g' j)).Quotient := by
          change (r + 1) + 1 ≤ Nat.card c'.Quotient; omega
        exact ih (Fintype.card A - Nat.card c'.Quotient) (by omega) (r + 1) g' rfl hr'_le
  · have : Infinite A := not_finite_iff_infinite.mp hfin
    let J : Type w := {p : A × A // p.1 ≠ p.2}
    have hcard : Cardinal.mk J ≤ Cardinal.mk A := by
      calc
        Cardinal.mk J ≤ Cardinal.mk (A × A) := Cardinal.mk_subtype_le _
        _ = Cardinal.mk A * Cardinal.mk A := by simp [Cardinal.mk_prod]
        _ = Cardinal.mk A := Cardinal.mul_eq_self (Cardinal.infinite_iff.mp inferInstance)
    rw [Cardinal.le_def] at hcard
    obtain ⟨emb⟩ := hcard
    choose g hg using fun p : J ↦ hsep p.property
    let h : ↥(Set.univ : Set A) → (A →[L] B) := fun x ↦
      if hx : ∃ p : J, emb p = x.val then g (Classical.choose hx) else g₀
    have hh_emb : ∀ p : J, h ⟨emb p, Set.mem_univ _⟩ = g p := fun p ↦ by
      dsimp only [h]; split_ifs with hx
      · exact congrArg g (emb.injective (Classical.choose_spec hx))
      · exact False.elim (hx ⟨p, rfl⟩)
    refine ⟨h, eq_bot_iff.mpr fun a b hab ↦ ?_⟩
    rw [Congruence.bot_rel]; by_contra hne
    let p : J := ⟨(a, b), hne⟩
    have hmem := Congruence.iInf_rel.mp hab ⟨emb p, Set.mem_univ _⟩
    rw [hh_emb p, Congruence.ker_rel] at hmem
    exact hg p hmem

section BurrisSankappanavar

variable {L : Language.{u, v}} [L.IsAlgebraic]

/-- **Universe-Polymorphic Kernel-Intersection Sufficiency**: over an algebraic language `L`, if a
family `h : I → (A →[L] B)` (indexed by `I` in any universe) satisfies `(⨅ i, Congruence.ker (h i))
= ⊥`, then `A ∈ classISP {B}`. -/
theorem mem_classISP_singleton_of_iInf_ker_eq_bot {A B : Bundled.{w} L.Structure} {I : Type*}
    (h : I → (A →[L] B)) (hker : (⨅ i, Congruence.ker (h i)) = ⊥) :
    A ∈ classISP {B} := by
  classical
  let J : Type w := {p : A × A // p.1 ≠ p.2}
  have hex : ∀ p : J, ∃ i : I, h i p.val.1 ≠ h i p.val.2 := fun p ↦ by
    by_contra hno; push Not at hno
    have hrel : (⨅ i, Congruence.ker (h i)) p.val.1 p.val.2 := Congruence.iInf_rel.mpr hno
    rw [hker, Congruence.bot_rel] at hrel; exact p.property hrel
  choose idx hidx using hex
  let g : J → (A →[L] B) := fun p ↦ h (idx p)
  have hg_inj : Function.Injective (Hom.pi g) := by
    rw [Hom.injective_pi_iff]
    refine eq_bot_iff.mpr fun x y hxy ↦ ?_
    rw [Congruence.bot_rel]; by_contra hne
    exact hidx ⟨(x, y), hne⟩ (Congruence.iInf_rel.mp hxy ⟨(x, y), hne⟩)
  exact mem_classISP_singleton_iff_embedding.mpr ⟨J, ⟨Embedding.ofInjective hg_inj⟩⟩

/-- **Burris–Sankappanavar Kernel-Intersection Criterion**: over an algebraic language `L`,
`A ∈ classISP {B}` if and only if there exist `I : Type w` and `h : I → (A →[L] B)` with
`(⨅ i, Congruence.ker (h i)) = ⊥`. -/
theorem mem_classISP_singleton_iff_exists_hom_iInf_ker_eq_bot {A B : Bundled.{w} L.Structure} :
    A ∈ classISP {B} ↔ ∃ (I : Type w) (h : I → (A →[L] B)), (⨅ i, Congruence.ker (h i)) = ⊥ := by
  refine ⟨?_, fun ⟨_, h, hker⟩ ↦ mem_classISP_singleton_of_iInf_ker_eq_bot h hker⟩
  rw [mem_classISP_singleton_iff_embedding]
  rintro ⟨I, ⟨e⟩⟩
  let h : I → (A →[L] B) := fun i ↦ (Hom.proj L (fun _ : I ↦ (B : Type w)) i).comp e.toHom
  have hpi : Hom.pi h = e.toHom := Hom.ext fun _ ↦ rfl
  exact ⟨I, h, by rw [← Congruence.ker_pi, hpi, Congruence.ker_eq_bot_iff]; exact e.injective⟩

/-- **Homomorphism-Separation Criterion**: over an algebraic language `L`, `A ∈ classISP {B}` iff
every pair of distinct elements of `A` is separated by an `L`-homomorphism `A →[L] B`. -/
theorem mem_classISP_singleton_iff_forall_ne_exists_hom {A B : Bundled.{w} L.Structure} :
    A ∈ classISP {B} ↔ ∀ ⦃a b : A⦄, a ≠ b → ∃ h : A →[L] B, h a ≠ h b := by
  refine ⟨fun hA a b hab ↦ ?_, fun hsep ↦ ?_⟩
  · rcases mem_classISP_singleton_iff_exists_hom_iInf_ker_eq_bot.mp hA with ⟨I, h, hker⟩
    by_contra hno; push Not at hno
    have hrel : (⨅ i, Congruence.ker (h i)) a b := Congruence.iInf_rel.mpr fun i ↦ hno (h i)
    rw [hker, Congruence.bot_rel] at hrel; exact hab hrel
  · classical
    let I := {p : A × A // p.1 ≠ p.2}
    choose g hg using fun p : I ↦ hsep p.property
    refine mem_classISP_singleton_of_iInf_ker_eq_bot g (eq_bot_iff.mpr fun a b hab ↦ ?_)
    rw [Congruence.bot_rel]; by_contra hne
    exact hg ⟨(a, b), hne⟩ (Congruence.iInf_rel.mp hab ⟨(a, b), hne⟩)

/-- **Carrier-Subset Index Bound**: over an algebraic language `L`, `A ∈ classISP {B}` iff there
exist a subset `I₀ : Set A` (with `I₀ = Set.univ` whenever `Nontrivial A`) and `h : I₀ → (A →[L] B)`
such that `(⨅ i, Congruence.ker (h i)) = ⊥`. -/
theorem mem_classISP_singleton_iff_exists_subset_iInf_ker_eq_bot
    {A B : Bundled.{w} L.Structure} :
    A ∈ classISP {B} ↔
      ∃ (I₀ : Set A) (h : I₀ → (A →[L] B)),
        (Nontrivial A → I₀ = Set.univ) ∧ (⨅ i, Congruence.ker (h i)) = ⊥ := by
  refine ⟨fun hA ↦ ?_, fun ⟨_, h, _, hker⟩ ↦ mem_classISP_singleton_of_iInf_ker_eq_bot h hker⟩
  have hsep := mem_classISP_singleton_iff_forall_ne_exists_hom.mp hA
  by_cases hnt : Nontrivial A
  · obtain ⟨h, hker⟩ := exists_univ_indexed_ker_eq_bot_of_nontrivial (A := A) hsep
    exact ⟨Set.univ, h, fun _ ↦ rfl, hker⟩
  · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnt
    exact ⟨∅, fun i ↦ False.elim i.property, fun h ↦ absurd h hnt, Subsingleton.elim _ _⟩

/-- **Burris–Sankappanavar Equivalence (`TFAE`)**: over an algebraic language `L`, for any bundled
`L`-structures `A, B` in universe `w`, the following four conditions are equivalent:
1. `A ∈ classISP {B}`;
2. there exist `I : Type w` and `h : I → (A →[L] B)` with `(⨅ i, Congruence.ker (h i)) = ⊥`;
3. for every `a ≠ b` in `A`, there exists `h : A →[L] B` with `h a ≠ h b`;
4. there exist `I₀ : Set A` (equal to `Set.univ` whenever `Nontrivial A`) and `h : I₀ → (A →[L] B)`
   with `(⨅ i, Congruence.ker (h i)) = ⊥`. -/
theorem mem_classISP_singleton_tfae (A B : Bundled.{w} L.Structure) :
    List.TFAE
      [A ∈ classISP {B},
       ∃ (I : Type w) (h : I → (A →[L] B)), (⨅ i, Congruence.ker (h i)) = ⊥,
       ∀ ⦃a b : A⦄, a ≠ b → ∃ h : A →[L] B, h a ≠ h b,
       ∃ (I₀ : Set A) (h : I₀ → (A →[L] B)),
         (Nontrivial A → I₀ = Set.univ) ∧ (⨅ i, Congruence.ker (h i)) = ⊥] := by
  tfae_have 1 ↔ 2 := mem_classISP_singleton_iff_exists_hom_iInf_ker_eq_bot
  tfae_have 1 ↔ 3 := mem_classISP_singleton_iff_forall_ne_exists_hom
  tfae_have 1 ↔ 4 := mem_classISP_singleton_iff_exists_subset_iInf_ker_eq_bot
  tfae_finish

end BurrisSankappanavar

/-! ### Tychonoff Quasi-Identity Characterization of `classISP {A}` for Finite `A` -/

section QuasiIdentityCompactness

/-- Satisfaction of any finitary quasi-identity `q : L.QuasiIdentity` transfers from a class `K` of
bundled `L`-structures to every member of `classISP K`. -/
theorem QuasiIdentity.Holds.of_mem_classISP {L : Language.{u, v}} {q : L.QuasiIdentity}
    {K : Set (Bundled.{w} L.Structure)} {B : Bundled.{w} L.Structure}
    (hK : ∀ A ∈ K, q.Holds A) (hB : B ∈ classISP K) : q.Holds B := by
  rw [classISP_eq_classS_classP] at hB
  rcases hB with ⟨P, ⟨ι, fam, hfam, ⟨eP⟩⟩, ⟨eB⟩⟩
  exact ((QuasiIdentity.Holds.pi fun i ↦ hK (fam i) (hfam i)).of_equiv eP.symm).of_embedding eB

@[ext]
private structure DiscreteElem (α : Type w) : Type w where
  ofVal ::
  val : α

private instance {α : Type w} : TopologicalSpace (DiscreteElem α) := ⊥

private instance {α : Type w} : DiscreteTopology (DiscreteElem α) := ⟨rfl⟩

private instance {α : Type w} [Finite α] : Finite (DiscreteElem α) :=
  Finite.of_injective DiscreteElem.val fun ⟨_⟩ ⟨_⟩ h ↦ congrArg DiscreteElem.ofVal h

/-- **Finite Quasi-Identity Characterization of `classISP {A}`**: over an algebraic language `L`,
for any finite bundled `L`-structure `A` and any bundled `L`-structure `B` in universe `w`,
`B ∈ classISP {A}` if and only if every finitary quasi-identity holding in `A` also holds in `B`. -/
theorem mem_classISP_singleton_iff_forall_quasiIdentity {L : Language.{u, v}} [L.IsAlgebraic]
    {A B : Bundled.{w} L.Structure} [Finite A] :
    B ∈ classISP {A} ↔ ∀ q : L.QuasiIdentity, q.Holds A → q.Holds B := by
  refine ⟨fun hB q hqA ↦
    QuasiIdentity.Holds.of_mem_classISP (fun _ hC ↦ (Set.mem_singleton_iff.mp hC) ▸ hqA) hB,
    fun hq ↦ ?_⟩
  rw [mem_classISP_singleton_iff_forall_ne_exists_hom]
  intro x y hxy
  by_cases hA_emp : IsEmpty A
  · have htrivA : (QuasiIdentity.ofEquation (L := L) 2 (Term.var 0) (Term.var 1)).Holds A :=
      (QuasiIdentity.ofEquation_holds_iff _ _).mpr fun v ↦ IsEmpty.elim hA_emp (v 0)
    have htrivB := (QuasiIdentity.ofEquation_holds_iff _ _).mp (hq _ htrivA)
    exact False.elim (hxy (htrivB ![x, y]))
  · obtain ⟨a₀⟩ : Nonempty A := not_isEmpty_iff.mp hA_emp
    have : Nonempty (DiscreteElem A) := ⟨DiscreteElem.ofVal a₀⟩
    let Constr := Σ k : ℕ, L.Functions k × (Fin k → B)
    let D_ne : Set (B → DiscreteElem A) :=
      (fun g : B → DiscreteElem A ↦ (g x, g y)) ⁻¹'
        {p : DiscreteElem A × DiscreteElem A | p.1.val ≠ p.2.val}
    let K : Constr → Set (B → DiscreteElem A) := fun c ↦
      (fun g : B → DiscreteElem A ↦
        (g (Structure.funMap c.2.1 c.2.2),
         DiscreteElem.ofVal (Structure.funMap c.2.1 fun j ↦ (g (c.2.2 j)).val))) ⁻¹'
        {p : DiscreteElem A × DiscreteElem A | p.1 = p.2}
    have hD_closed : IsClosed D_ne :=
      (isClosed_discrete _).preimage ((continuous_apply x).prodMk (continuous_apply y))
    have hK_closed : ∀ c : Constr, IsClosed (K c) := fun c ↦
      (isClosed_discrete _).preimage <|
        (continuous_apply (Structure.funMap c.2.1 c.2.2)).prodMk <|
          (continuous_of_discreteTopology (f := fun tup : Fin c.1 → DiscreteElem A ↦
            DiscreteElem.ofVal (Structure.funMap c.2.1 fun j ↦ (tup j).val))).comp
            (continuous_pi fun j ↦ continuous_apply (c.2.2 j))
    by_contra hno_hom
    have hdisj : Disjoint D_ne (⋂ c : Constr, K c) := Set.disjoint_left.mpr fun g hgD hgK ↦
      hno_hom ⟨⟨fun b ↦ (g b).val,
        fun {k} s d ↦ congrArg DiscreteElem.val (Set.mem_iInter.mp hgK ⟨k, s, d⟩),
        fun {_} r ↦ isEmptyElim r⟩, hgD⟩
    obtain ⟨F, hF_disj⟩ := hD_closed.isCompact.elim_finite_subfamily_closed K hK_closed hdisj
    classical
    let S : Finset B :=
      insert x <| insert y <|
        F.biUnion fun c ↦ insert (Structure.funMap c.2.1 c.2.2) (Finset.univ.image c.2.2)
    have hxS : x ∈ S := Finset.mem_insert_self _ _
    have hyS : y ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hres : ∀ c ∈ F, Structure.funMap c.2.1 c.2.2 ∈ S := fun c hc ↦
      Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
        Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_insert_self _ _⟩
    have harg : ∀ (c : Constr) (_ : c ∈ F) (j : Fin c.1), c.2.2 j ∈ S := fun c hc j ↦
      Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
        Finset.mem_biUnion.mpr ⟨c, hc,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem c.2.2 (Finset.mem_univ j))⟩
    let e : S ≃ Fin S.card := S.equivFin
    let premOf : {c : Constr // c ∈ F} → L.Term (Fin S.card) × L.Term (Fin S.card) := fun item ↦
      (Term.func item.val.2.1 (fun j ↦ Term.var
          (e ⟨item.val.2.2 j, harg item.val item.property j⟩)),
       Term.var (e ⟨Structure.funMap item.val.2.1 item.val.2.2, hres item.val item.property⟩))
    let q : L.QuasiIdentity :=
      { arity := S.card
        premises := F.attach.toList.map premOf
        lhs := Term.var (e ⟨x, hxS⟩)
        rhs := Term.var (e ⟨y, hyS⟩) }
    have hqA : q.Holds A := by
      rw [QuasiIdentity.holds_iff]
      intro v hv
      let g : B → DiscreteElem A := fun b ↦
        if hb : b ∈ S then DiscreteElem.ofVal (v (e ⟨b, hb⟩)) else DiscreteElem.ofVal a₀
      have hg_mem : ∀ (b : B) (hb : b ∈ S), (g b).val = v (e ⟨b, hb⟩) := fun b hb ↦ by
        dsimp only [g]; split_ifs; rfl
      have hgK : g ∈ ⋂ c ∈ F, K c := Set.mem_iInter₂.mpr fun c hc ↦ by
        have hmem_prem : premOf ⟨c, hc⟩ ∈ q.premises :=
          List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_attach F ⟨c, hc⟩))
        have heq := hv _ hmem_prem
        simp only [premOf, Term.realize_func, Term.realize_var] at heq
        ext : 1
        change (g (Structure.funMap c.2.1 c.2.2)).val =
          Structure.funMap c.2.1 fun j ↦ (g (c.2.2 j)).val
        rw [hg_mem _ (hres c hc)]
        exact heq.symm.trans
          (congrArg (Structure.funMap c.2.1) (funext fun j ↦ (hg_mem _ (harg c hc j)).symm))
      have hg_not_D : g ∉ D_ne := fun hgD ↦ Set.disjoint_left.mp hF_disj hgD hgK
      change ¬ (g x).val ≠ (g y).val at hg_not_D
      push Not at hg_not_D
      rw [hg_mem x hxS, hg_mem y hyS] at hg_not_D
      exact hg_not_D
    let w : Fin S.card → B := fun i ↦ (e.symm i).val
    have hw_prem : ∀ p ∈ q.premises, p.1.realize w = p.2.realize w := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨item, _, rfl⟩
      simp only [premOf, Term.realize_func, Term.realize_var, w, _root_.Equiv.symm_apply_apply]
    have hw_concl := (QuasiIdentity.holds_iff q B).mp (hq q hqA) w hw_prem
    simp only [q, Term.realize_var, w, _root_.Equiv.symm_apply_apply] at hw_concl
    exact hxy hw_concl

end QuasiIdentityCompactness

/-! ### Classical Propositional Logic `2`-Valuedness and Reducedness Benchmark -/

section ClassicalBenchmark

/-- The Leibniz congruence of `{true}` on `Bool` over `classicalPropLang` is `⊥`. -/
@[simp] theorem leibnizCong_boolClassicalMatrix :
    leibnizCong classicalPropLang Bool ({true} : Set Bool) = ⊥ := by
  refine eq_bot_iff.mpr fun a b hab ↦ ?_
  have hmem := leibnizCong_isCompatibleWith.mem_iff hab
  simp only [Set.mem_singleton_iff] at hmem
  exact Congruence.bot_rel.mpr (Bool.eq_iff_iff.mpr hmem)

/-- `boolClassicalMatrix` is Leibniz-reduced. -/
theorem boolClassicalMatrix_isLeibnizReduced : boolClassicalMatrix.IsLeibnizReduced :=
  leibnizCong_boolClassicalMatrix

/-- The Suszko congruence of `boolClassicalMatrix` relative to `boolClassicalMatrix.logic Var` is
`⊥` for every variable type `Var`. -/
@[simp] theorem suszkoCong_boolClassicalMatrix (Var : Type uV) :
    suszkoCong (boolClassicalMatrix.logic Var) Bool ({true} : Set Bool) = ⊥ :=
  suszkoCong_eq_bot_of_leibnizCong_eq_bot (boolClassicalMatrix.isModelOf_logic Var)
    leibnizCong_boolClassicalMatrix

/-- `boolClassicalMatrix` is a reduced matrix model of `boolClassicalMatrix.logic Var` for every
variable type `Var`. -/
theorem boolClassicalMatrix_isReducedModelOf_logic (Var : Type uV) :
    boolClassicalMatrix.IsReducedModelOf (boolClassicalMatrix.logic Var) :=
  ⟨boolClassicalMatrix.isModelOf_logic Var, suszkoCong_boolClassicalMatrix Var⟩

/-- `boolClassicalMatrix` is a reduced matrix model of `boolClassicalMatrix.logic ℕ`. -/
theorem boolClassicalMatrix_isReducedModelOf :
    boolClassicalMatrix.IsReducedModelOf (boolClassicalMatrix.logic ℕ) :=
  boolClassicalMatrix_isReducedModelOf_logic ℕ

/-- Over any variable type `Var` with at least two distinct variables, every finite characteristic
matrix `M` (in any universe `w`) for `boolClassicalMatrix.logic Var` has `2 ≤ Nat.card M`. -/
theorem two_le_card_of_isCharacteristicFor_boolClassicalLogic {Var : Type uV} [Nontrivial Var]
    (M : classicalPropLang.LogicalMatrix.{0, 0, w}) [Finite M]
    (hchar : M.IsCharacteristicFor (boolClassicalMatrix.logic Var)) :
    2 ≤ Nat.card M := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Var
  by_contra hlt
  have hle1 : Nat.card M ≤ 1 := by omega
  have : Subsingleton M := ⟨fun a b ↦ by
    by_contra hab
    have : Nontrivial M := ⟨⟨a, b, hab⟩⟩
    let _ : Fintype M := Fintype.ofFinite M
    have hgt : 1 < Nat.card M := Nat.card_eq_fintype_card (α := M) ▸ Fintype.one_lt_card
    omega⟩
  by_cases hemp : IsEmpty M
  · have hent : M.Entails (∅ : Set (classicalPropLang.Term Var)) (Term.var x) :=
      fun v _ ↦ IsEmpty.elim hemp (v x)
    exact not_isTheorem_var_boolClassicalLogic x ((hchar ∅ (Term.var x)).mpr hent)
  · obtain ⟨m₀⟩ : Nonempty M := not_isEmpty_iff.mp hemp
    by_cases hm₀ : m₀ ∈ M.designated
    · have hent : M.Entails (∅ : Set (classicalPropLang.Term Var)) (Term.var x) := fun v _ ↦ by
        simp only [Term.realize_var]; rw [Subsingleton.elim (v x) m₀]; exact hm₀
      exact not_isTheorem_var_boolClassicalLogic x ((hchar ∅ (Term.var x)).mpr hent)
    · have hent : M.Entails ({Term.var x} : Set (classicalPropLang.Term Var)) (Term.var y) :=
        fun v hv ↦ False.elim <| hm₀ <| by
          have hx_mem : v x ∈ M.designated := hv (Term.var x) rfl
          rwa [Subsingleton.elim (v x) m₀] at hx_mem
      have hcl : boolClassicalMatrix.Entails {Term.var x} (Term.var y) :=
        LogicalMatrix.logic_entails _ |>.mp ((hchar {Term.var x} (Term.var y)).mpr hent)
      classical
      let v : Var → Bool := fun z ↦ decide (z = x)
      have hy_true : (Term.var y : classicalPropLang.Term Var).realize v = true :=
        boolClassicalMatrix_entails.mp hcl v fun γ hγ ↦ by
          rw [Set.mem_singleton_iff.mp hγ]; exact decide_eq_true rfl
      have hy_false : (Term.var y : classicalPropLang.Term Var).realize v = false :=
        decide_eq_false hxy.symm
      exact Bool.false_ne_true (hy_false.symm.trans hy_true)

/-- Over any variable type `Var` with at least two distinct variables, classical propositional
logic `boolClassicalMatrix.logic Var` is `2`-valued at carrier universe `0`. -/
theorem isNValuedAt_two_boolClassicalLogic (Var : Type uV) [Nontrivial Var] :
    (boolClassicalMatrix.logic Var).IsNValuedAt.{0, 0, uV, 0} 2 :=
  ⟨⟨boolClassicalMatrix, inferInstance, boolClassicalMatrix.isCharacteristicFor_logic Var,
      boolClassicalMatrix_isReducedModelOf_logic Var, by simp⟩,
    fun M hF hC _ ↦ @two_le_card_of_isCharacteristicFor_boolClassicalLogic _ _ M hF hC⟩

/-- Classical propositional logic `boolClassicalMatrix.logic ℕ` is `2`-valued. -/
theorem isNValuedAt_two_boolClassicalLogic_nat :
    (boolClassicalMatrix.logic ℕ).IsNValuedAt.{0, 0, 0, 0} 2 :=
  isNValuedAt_two_boolClassicalLogic ℕ

/-- The two-element Boolean carrier `Bool` belongs to `(boolClassicalMatrix.logic Var).algClass`. -/
theorem bool_mem_algClass_boolClassicalLogic (Var : Type uV) :
    Bundled.of (c := classicalPropLang.Structure) Bool ∈
      (boolClassicalMatrix.logic Var).algClass.{0, 0, uV, 0} :=
  ⟨{true}, boolClassicalMatrix_isReducedModelOf_logic Var⟩

end ClassicalBenchmark

end FirstOrder.Language
