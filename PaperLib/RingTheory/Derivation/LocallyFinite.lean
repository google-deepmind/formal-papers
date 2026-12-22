module

public import PaperLib.LinearAlgebra.End.LocallyNilpotentSet
public import TauCeti.Algebra.Lie.Derivation.Basic

import Mathlib.Data.List.GetD

/-!
# Locally Finite and Locally Nilpotent Sets of Derivations

Given a commutative ring $R$ and an $R$-algebra $B$ (possibly non-unital and non-associative),
every derivation $D \in \mathrm{Der}_R(B)$ satisfies the Leibniz rule $D(xy) = D(x)y + xD(y)$.
This Leibniz identity forces the locally finite submodule of any set of derivations
$\Delta \subseteq \mathrm{Der}_R(B)$ to be closed under multiplication, forming a non-unital
subalgebra in general and a unital subalgebra when $B$ is associative and unital. For associative
unital $R$-algebras, an iterated word Leibniz rule expanding $(D_1 \circ \cdots \circ D_m)(ab)$
over all $2^m$ boolean masks further shows that both the uniformly locally nilpotent elements and
(via König's lemma on the infinite binary tree) the locally nilpotent elements form $R$-subalgebras
of $B$, yielding immediate generator criteria whenever $B = R[S]$.

All three subalgebra closure theorems and their generator criteria are also specialized to
Mathlib's commutative `Derivation R B B` via `TauCeti.derivationEquivDerivationLieAlgebra`.

## Main declarations

- `TauCeti.derivationLieAlgebra.mul_mem_locfinSubmodule`,
  `TauCeti.derivationLieAlgebra.locfinNonUnitalSubalgebra`,
  `TauCeti.derivationLieAlgebra.locfinSubalgebra`,
  `TauCeti.derivationLieAlgebra.locfinSubalgebra_eq_top_iff`,
  `TauCeti.derivationLieAlgebra.isLocallyFiniteSet_iff_of_adjoin_eq_top`:
  multiplicative closure of the locally finite submodule of a set of derivations, bundled as a
  non-unital subalgebra (for non-unital non-associative algebras) and as a unital subalgebra, with
  algebra-generator criterion.
- `TauCeti.derivationLieAlgebra.leftSubword`, `TauCeti.derivationLieAlgebra.rightSubword`,
  `TauCeti.derivationLieAlgebra.word_prod_mul_eq_sum`,
  `TauCeti.derivationLieAlgebra.uniformlyLocallyNilpotentSubalgebra`,
  `TauCeti.derivationLieAlgebra.locallyNilpotentSubalgebra`,
  `TauCeti.derivationLieAlgebra.isUniformlyLocallyNilpotentSet_iff_of_adjoin_eq_top`,
  `TauCeti.derivationLieAlgebra.isLocallyNilpotentSet_iff_of_adjoin_eq_top`:
  iterated word Leibniz expansion over boolean masks, subalgebra closure of uniform and ordinary
  local nilpotency for derivation sets, and generator criteria (`*_of_adjoin_eq_top`).
- `Derivation.locfinSubalgebra`, `Derivation.uniformlyLocallyNilpotentSubalgebra`,
  `Derivation.locallyNilpotentSetSubalgebra`:
  commutative `Derivation R B B` specializations with `_def`, `@[simp, grind =] mem_*_iff`,
  `*_eq_top_iff`, and `*_of_adjoin_eq_top` APIs.

## References

* Michael Chitayat, Daniel Daigle, Andriy Regeta, *Locally finite sets of derivations*,
  arXiv:2606.08677 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Locally finite subalgebra of a set of derivations -/

namespace TauCeti.derivationLieAlgebra

section NonUnitalNonAssoc

variable {R B : Type*} [CommRing R] [NonUnitalNonAssocRing B] [Module R B]
  [SMulCommClass R B B] [IsScalarTower R B B]

/-- The locally finite submodule of a set of derivations $\Delta \subseteq \mathrm{Der}_R(B)$ on
any non-unital non-associative $R$-algebra $B$ is closed under multiplication. -/
theorem mul_mem_locfinSubmodule (Δ : Set (derivationLieAlgebra R B)) {x y : B}
    (hx : x ∈ Module.End.locfinSubmodule B (Subtype.val '' Δ))
    (hy : y ∈ Module.End.locfinSubmodule B (Subtype.val '' Δ)) :
    x * y ∈ Module.End.locfinSubmodule B (Subtype.val '' Δ) := by
  classical
  rw [Module.End.mem_locfinSubmodule_iff] at hx hy ⊢
  obtain ⟨U, ⟨sU, hsU⟩, hxU, hUinv⟩ := hx
  obtain ⟨V, ⟨sV, hsV⟩, hyV, hVinv⟩ := hy
  let W : Submodule R B :=
    Submodule.span R ((sU ×ˢ sV).image (fun p : B × B ↦ p.1 * p.2) : Set B)
  have hWFG : W.FG := ⟨(sU ×ˢ sV).image (fun p : B × B ↦ p.1 * p.2), rfl⟩
  have hmulW : ∀ u ∈ U, ∀ v ∈ V, u * v ∈ W := by
    intro u hu v hv
    rw [← hsU] at hu
    induction hu using Submodule.span_induction with
    | mem u₀ hu₀ =>
      rw [← hsV] at hv
      induction hv using Submodule.span_induction with
      | mem v₀ hv₀ =>
        refine Submodule.subset_span ?_
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨(u₀, v₀), Finset.mem_product.mpr ⟨hu₀, hv₀⟩, rfl⟩
      | zero => rw [mul_zero]; exact W.zero_mem
      | add v₁ v₂ _ _ ih₁ ih₂ => rw [mul_add]; exact W.add_mem ih₁ ih₂
      | smul r v₁ _ ih => rw [mul_smul_comm]; exact W.smul_mem r ih
    | zero => rw [zero_mul]; exact W.zero_mem
    | add u₁ u₂ _ _ ih₁ ih₂ => rw [add_mul]; exact W.add_mem ih₁ ih₂
    | smul r u₁ _ ih => rw [smul_mul_assoc]; exact W.smul_mem r ih
  refine ⟨W, hWFG, hmulW x hxU y hyV, ?_⟩
  rintro _ ⟨D, hDΔ, rfl⟩ w hw
  induction hw using Submodule.span_induction with
  | mem p hp =>
    rw [Finset.mem_coe, Finset.mem_image] at hp
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := hp
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    have huU : u ∈ U := by rw [← hsU]; exact Submodule.subset_span hu
    have hvV : v ∈ V := by rw [← hsV]; exact Submodule.subset_span hv
    rw [TauCeti.derivationLieAlgebra.leibniz]
    exact W.add_mem
      (hmulW _ (hUinv _ ⟨D, hDΔ, rfl⟩ u huU) v hvV)
      (hmulW u huU _ (hVinv _ ⟨D, hDΔ, rfl⟩ v hvV))
  | zero => rw [map_zero]; exact W.zero_mem
  | add w₁ w₂ _ _ ih₁ ih₂ => rw [map_add]; exact W.add_mem ih₁ ih₂
  | smul r w₁ _ ih => rw [map_smul]; exact W.smul_mem r ih

/-- The locally finite elements for a set of derivations $\Delta \subseteq \mathrm{Der}_R(B)$ on a
non-unital non-associative $R$-algebra form a non-unital subalgebra `NonUnitalSubalgebra R B`. -/
@[expose] def locfinNonUnitalSubalgebra (Δ : Set (derivationLieAlgebra R B)) :
    NonUnitalSubalgebra R B where
  toSubmodule := Module.End.locfinSubmodule B (Subtype.val '' Δ)
  mul_mem' hx hy := mul_mem_locfinSubmodule Δ hx hy

/-- Explicit definitional unfolding of `TauCeti.derivationLieAlgebra.locfinNonUnitalSubalgebra`. -/
theorem locfinNonUnitalSubalgebra_def (Δ : Set (derivationLieAlgebra R B)) :
    (locfinNonUnitalSubalgebra Δ).toSubmodule =
      Module.End.locfinSubmodule B (Subtype.val '' Δ) :=
  rfl

/-- Membership criterion for `TauCeti.derivationLieAlgebra.locfinNonUnitalSubalgebra`. -/
@[simp, grind =]
theorem mem_locfinNonUnitalSubalgebra_iff (Δ : Set (derivationLieAlgebra R B)) {x : B} :
    x ∈ locfinNonUnitalSubalgebra Δ ↔
      x ∈ Module.End.locfinSubmodule B (Subtype.val '' Δ) :=
  Iff.rfl

/-- `locfinNonUnitalSubalgebra Δ = ⊤` if and only if `Subtype.val '' Δ` is locally finite. -/
theorem locfinNonUnitalSubalgebra_eq_top_iff (Δ : Set (derivationLieAlgebra R B)) :
    locfinNonUnitalSubalgebra Δ = ⊤ ↔ Module.End.IsLocallyFiniteSet (Subtype.val '' Δ) := by
  rw [← Module.End.locfinSubmodule_eq_top_iff, SetLike.ext_iff, SetLike.ext_iff]
  simp [mem_locfinNonUnitalSubalgebra_iff]

end NonUnitalNonAssoc

section AssociativeUnital

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B]

private theorem one_mem_locfinSubmodule (Δ : Set (derivationLieAlgebra R B)) :
    (1 : B) ∈ Module.End.locfinSubmodule B (Subtype.val '' Δ) := by
  rw [Module.End.mem_locfinSubmodule_iff]
  refine ⟨Submodule.span R {(1 : B)}, Submodule.fg_span (Set.finite_singleton 1),
    Submodule.subset_span rfl, ?_⟩
  rintro _ ⟨D, -, rfl⟩ u hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases Set.mem_singleton_iff.mp hx with rfl
    rw [TauCeti.derivationLieAlgebra.apply_one_eq_zero]
    exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul r x _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih

/-- The locally finite elements for a set of derivations $\Delta \subseteq \mathrm{Der}_R(B)$ on an
associative unital $R$-algebra $B$ form a unital $R$-subalgebra `Subalgebra R B`. -/
@[expose] def locfinSubalgebra (Δ : Set (derivationLieAlgebra R B)) : Subalgebra R B where
  carrier := (Module.End.locfinSubmodule B (Subtype.val '' Δ) : Set B)
  one_mem' := by exact one_mem_locfinSubmodule Δ
  mul_mem' hx hy := mul_mem_locfinSubmodule Δ hx hy
  zero_mem' := (Module.End.locfinSubmodule B (Subtype.val '' Δ)).zero_mem
  add_mem' hx hy := (Module.End.locfinSubmodule B (Subtype.val '' Δ)).add_mem hx hy
  algebraMap_mem' r := by
    change algebraMap R B r ∈ Module.End.locfinSubmodule B (Subtype.val '' Δ)
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Module.End.locfinSubmodule B (Subtype.val '' Δ)).smul_mem r (one_mem_locfinSubmodule Δ)

/-- Explicit definitional unfolding of `TauCeti.derivationLieAlgebra.locfinSubalgebra`. -/
theorem locfinSubalgebra_def (Δ : Set (derivationLieAlgebra R B)) :
    (locfinSubalgebra Δ).toSubmodule =
      Module.End.locfinSubmodule B (Subtype.val '' Δ) :=
  rfl

/-- Membership criterion for `TauCeti.derivationLieAlgebra.locfinSubalgebra`. -/
@[simp, grind =]
theorem mem_locfinSubalgebra_iff (Δ : Set (derivationLieAlgebra R B)) {x : B} :
    x ∈ locfinSubalgebra Δ ↔ x ∈ Module.End.locfinSubmodule B (Subtype.val '' Δ) :=
  Iff.rfl

/-- `locfinSubalgebra Δ = ⊤` if and only if `Subtype.val '' Δ` is locally finite. -/
theorem locfinSubalgebra_eq_top_iff (Δ : Set (derivationLieAlgebra R B)) :
    locfinSubalgebra Δ = ⊤ ↔ Module.End.IsLocallyFiniteSet (Subtype.val '' Δ) := by
  rw [← Module.End.locfinSubmodule_eq_top_iff, SetLike.ext_iff, SetLike.ext_iff]
  simp [mem_locfinSubalgebra_iff]

/-- Generator criterion for local finiteness of derivations: if $S$ generates $B$ as an $R$-algebra,
then $\Delta \subseteq \mathrm{Der}_R(B)$ is locally finite if and only if every $x \in S$ lies in
`locfinSubalgebra Δ`. -/
theorem isLocallyFiniteSet_iff_of_adjoin_eq_top (Δ : Set (derivationLieAlgebra R B)) {S : Set B}
    (hS : Algebra.adjoin R S = ⊤) :
    Module.End.IsLocallyFiniteSet (Subtype.val '' Δ) ↔ ∀ x ∈ S, x ∈ locfinSubalgebra Δ := by
  rw [← locfinSubalgebra_eq_top_iff]
  constructor
  · intro htop x _
    rw [htop]
    trivial
  · intro h
    rw [eq_top_iff, ← hS]
    exact Algebra.adjoin_le h

/-! ### 2. Iterated word Leibniz rule and local nilpotency subalgebras -/

/-- Left subword of a list $w$ selected by a boolean mask $c : \mathrm{Fin}\,w.\mathrm{length} \to
\mathrm{Bool}$ (keeping entries where $c(i) = \mathrm{false}$). -/
@[expose] def leftSubword {α : Type*} : (w : List α) → (Fin w.length → Bool) → List α
  | [], _ => []
  | a :: w, c =>
    let tail := leftSubword w (fun i ↦ c i.succ)
    if c 0 = false then a :: tail else tail

/-- Right subword of a list $w$ selected by a boolean mask $c : \mathrm{Fin}\,w.\mathrm{length} \to
\mathrm{Bool}$ (keeping entries where $c(i) = \mathrm{true}$). -/
@[expose] def rightSubword {α : Type*} : (w : List α) → (Fin w.length → Bool) → List α
  | [], _ => []
  | a :: w, c =>
    let tail := rightSubword w (fun i ↦ c i.succ)
    if c 0 = true then a :: tail else tail

@[simp]
theorem leftSubword_nil {α : Type*} (c : Fin ([] : List α).length → Bool) :
    leftSubword [] c = [] :=
  rfl

@[simp]
theorem rightSubword_nil {α : Type*} (c : Fin ([] : List α).length → Bool) :
    rightSubword [] c = [] :=
  rfl

@[simp]
theorem leftSubword_cons_false {α : Type*} (a : α) (w : List α)
    (c : Fin (a :: w).length → Bool) (hc : c 0 = false) :
    leftSubword (a :: w) c = a :: leftSubword w (fun i ↦ c i.succ) := by
  simp [leftSubword, hc]

@[simp]
theorem leftSubword_cons_true {α : Type*} (a : α) (w : List α)
    (c : Fin (a :: w).length → Bool) (hc : c 0 = true) :
    leftSubword (a :: w) c = leftSubword w (fun i ↦ c i.succ) := by
  simp [leftSubword, hc]

@[simp]
theorem rightSubword_cons_false {α : Type*} (a : α) (w : List α)
    (c : Fin (a :: w).length → Bool) (hc : c 0 = false) :
    rightSubword (a :: w) c = rightSubword w (fun i ↦ c i.succ) := by
  simp [rightSubword, hc]

@[simp]
theorem rightSubword_cons_true {α : Type*} (a : α) (w : List α)
    (c : Fin (a :: w).length → Bool) (hc : c 0 = true) :
    rightSubword (a :: w) c = a :: rightSubword w (fun i ↦ c i.succ) := by
  simp [rightSubword, hc]

/-- The lengths of `leftSubword w c` and `rightSubword w c` sum to `w.length`. -/
theorem length_leftSubword_add_rightSubword {α : Type*} (w : List α)
    (c : Fin w.length → Bool) :
    (leftSubword w c).length + (rightSubword w c).length = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases hc : c 0
    · simp only [leftSubword_cons_false a w c hc, rightSubword_cons_false a w c hc,
        List.length_cons, Nat.succ_add]
      exact congrArg Nat.succ (ih fun i ↦ c i.succ)
    · simp only [leftSubword_cons_true a w c hc, rightSubword_cons_true a w c hc,
        List.length_cons, Nat.add_succ]
      exact congrArg Nat.succ (ih fun i ↦ c i.succ)

/-- Every element of `leftSubword w c` belongs to `w`. -/
theorem mem_of_mem_leftSubword {α : Type*} {w : List α} {c : Fin w.length → Bool} {a : α}
    (ha : a ∈ leftSubword w c) : a ∈ w := by
  induction w with
  | nil => simp at ha
  | cons x w ih =>
    cases hc : c 0
    · rw [leftSubword_cons_false x w c hc, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (ih ha)
    · rw [leftSubword_cons_true x w c hc] at ha
      exact List.mem_cons_of_mem x (ih ha)

/-- Every element of `rightSubword w c` belongs to `w`. -/
theorem mem_of_mem_rightSubword {α : Type*} {w : List α} {c : Fin w.length → Bool} {a : α}
    (ha : a ∈ rightSubword w c) : a ∈ w := by
  induction w with
  | nil => simp at ha
  | cons x w ih =>
    cases hc : c 0
    · rw [rightSubword_cons_false x w c hc] at ha
      exact List.mem_cons_of_mem x (ih ha)
    · rw [rightSubword_cons_true x w c hc, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (ih ha)

private def finConsEquiv {n : ℕ} : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun c := (c 0, fun i ↦ c i.succ)
  left_inv p := by
    ext
    · rfl
    · rfl
  right_inv c := by
    funext i
    refine Fin.cases rfl (fun j ↦ rfl) i

/-- Iterated word Leibniz rule: for any word $w = [D_1, \dots, D_m]$ of derivations in
$\mathrm{Der}_R(B)$ and any $a, b \in B$,
$(D_1 \circ \cdots \circ D_m)(ab)$ expands as the sum over all boolean masks
$c : \mathrm{Fin}\,m \to \mathrm{Bool}$ of
$(\mathrm{leftSubword}(w, c))(a) \cdot (\mathrm{rightSubword}(w, c))(b)$. -/
theorem word_prod_mul_eq_sum (w : List (derivationLieAlgebra R B)) (a b : B) :
    (w.map Subtype.val).prod (a * b) =
      ∑ c : Fin w.length → Bool,
        ((leftSubword w c).map Subtype.val).prod a *
          ((rightSubword w c).map Subtype.val).prod b := by
  induction w with
  | nil =>
    simp
  | cons D w ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, map_sum]
    have hsplit : ∀ f : (Fin (D :: w).length → Bool) → B,
        ∑ c : Fin (D :: w).length → Bool, f c =
          (∑ c : Fin w.length → Bool, f (Fin.cons false c)) +
            ∑ c : Fin w.length → Bool, f (Fin.cons true c) := by
      intro f
      change ∑ c : Fin (w.length + 1) → Bool, f c = _
      rw [← Equiv.sum_comp (finConsEquiv (n := w.length)) f, Fintype.sum_prod_type,
        Fintype.sum_bool, add_comm]
      rfl
    rw [hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [TauCeti.derivationLieAlgebra.leibniz]
    have hlF : leftSubword (D :: w) (Fin.cons false c) = D :: leftSubword w c :=
      leftSubword_cons_false D w (Fin.cons false c) rfl
    have hrF : rightSubword (D :: w) (Fin.cons false c) = rightSubword w c :=
      rightSubword_cons_false D w (Fin.cons false c) rfl
    have hlT : leftSubword (D :: w) (Fin.cons true c) = leftSubword w c :=
      leftSubword_cons_true D w (Fin.cons true c) rfl
    have hrT : rightSubword (D :: w) (Fin.cons true c) = D :: rightSubword w c :=
      rightSubword_cons_true D w (Fin.cons true c) rfl
    rw [hlF, hrF, hlT, hrT]
    simp [mul_apply_eq_comp]

private theorem word_prod_eq_zero_of_ge {Δ : Set (derivationLieAlgebra R B)} {x : B} {n : ℕ}
    (hx : ∀ w : List (Module.End R B),
      (∀ F ∈ w, F ∈ Subtype.val '' Δ) → w.length = n → w.prod x = 0)
    {w : List (Module.End R B)} (hw : ∀ F ∈ w, F ∈ Subtype.val '' Δ) (hlen : n ≤ w.length) :
    w.prod x = 0 := by
  let w₁ := w.take (w.length - n)
  let w₂ := w.drop (w.length - n)
  have hsplit : w₁ ++ w₂ = w := List.take_append_drop (w.length - n) w
  have hw₂_len : w₂.length = n := by
    rw [List.length_drop]
    omega
  have hw₂_mem : ∀ F ∈ w₂, F ∈ Subtype.val '' Δ :=
    fun F hF ↦ hw F (List.mem_of_mem_drop hF)
  rw [← hsplit, List.prod_append, mul_apply_eq_comp, hx w₂ hw₂_mem hw₂_len, map_zero]

/-- The uniformly locally nilpotent elements for a set of derivations
$\Delta \subseteq \mathrm{Der}_R(B)$ form a unital $R$-subalgebra `Subalgebra R B`. -/
@[expose] def uniformlyLocallyNilpotentSubalgebra (Δ : Set (derivationLieAlgebra R B)) :
    Subalgebra R B where
  carrier := {x : B | ∃ n > 0, ∀ w : List (Module.End R B),
    (∀ F ∈ w, F ∈ Subtype.val '' Δ) → w.length = n → w.prod x = 0}
  one_mem' := by
    refine ⟨1, Nat.one_pos, fun w hw hlen ↦ ?_⟩
    cases w with
    | nil => simp at hlen
    | cons F w' =>
      cases w' with
      | nil =>
        obtain ⟨D, -, rfl⟩ := hw F (by simp)
        simp
      | cons _ _ => simp at hlen
  mul_mem' := by
    rintro a b ⟨na, hna, ha⟩ ⟨nb, hnb, hb⟩
    refine ⟨na + nb, by omega, fun w hw hlen ↦ ?_⟩
    have hlift : ∃ wd : List (derivationLieAlgebra R B),
        (∀ D ∈ wd, D ∈ Δ) ∧ wd.map Subtype.val = w := by
      clear hlen
      induction w with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons F w' ih =>
        obtain ⟨D, hDΔ, rfl⟩ := hw F (by simp)
        obtain ⟨wd', hwd'Δ, hwd'eq⟩ := ih fun G hG ↦ hw G (List.mem_cons_of_mem _ hG)
        exact ⟨D :: wd', fun E hE ↦ by
          rcases List.mem_cons.mp hE with rfl | hE'
          · exact hDΔ
          · exact hwd'Δ E hE', by simp [hwd'eq]⟩
    obtain ⟨wd, hwdΔ, rfl⟩ := hlift
    rw [List.length_map] at hlen
    rw [word_prod_mul_eq_sum]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hsum : (leftSubword wd c).length + (rightSubword wd c).length = na + nb := by
      rw [length_leftSubword_add_rightSubword, hlen]
    by_cases hL : na ≤ (leftSubword wd c).length
    · have ha0 : ((leftSubword wd c).map Subtype.val).prod a = 0 :=
        word_prod_eq_zero_of_ge ha (fun F hF ↦ by
          obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hF
          exact ⟨D, hwdΔ D (mem_of_mem_leftSubword hD), rfl⟩) (by simpa using hL)
      rw [ha0, zero_mul]
    · have hR : nb ≤ (rightSubword wd c).length := by omega
      have hb0 : ((rightSubword wd c).map Subtype.val).prod b = 0 :=
        word_prod_eq_zero_of_ge hb (fun F hF ↦ by
          obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hF
          exact ⟨D, hwdΔ D (mem_of_mem_rightSubword hD), rfl⟩) (by simpa using hR)
      rw [hb0, mul_zero]
  zero_mem' := ⟨1, Nat.one_pos, fun w _ _ ↦ map_zero _⟩
  add_mem' := by
    rintro a b ⟨na, hna, ha⟩ ⟨nb, hnb, hb⟩
    refine ⟨max na nb, lt_of_lt_of_le hna (le_max_left na nb), fun w hw hlen ↦ ?_⟩
    rw [map_add,
      word_prod_eq_zero_of_ge ha hw (by rw [hlen]; exact le_max_left na nb),
      word_prod_eq_zero_of_ge hb hw (by rw [hlen]; exact le_max_right na nb),
      add_zero]
  algebraMap_mem' r := by
    refine ⟨1, Nat.one_pos, fun w hw hlen ↦ ?_⟩
    cases w with
    | nil => simp at hlen
    | cons F w' =>
      cases w' with
      | nil =>
        obtain ⟨D, -, rfl⟩ := hw F (by simp)
        simp
      | cons _ _ => simp at hlen

/-- Explicit definitional unfolding of
`TauCeti.derivationLieAlgebra.uniformlyLocallyNilpotentSubalgebra`. -/
theorem uniformlyLocallyNilpotentSubalgebra_def (Δ : Set (derivationLieAlgebra R B)) :
    (uniformlyLocallyNilpotentSubalgebra Δ : Set B) =
      {x : B | ∃ n > 0, ∀ w : List (Module.End R B),
        (∀ F ∈ w, F ∈ Subtype.val '' Δ) → w.length = n → w.prod x = 0} :=
  rfl

/-- Membership criterion for `TauCeti.derivationLieAlgebra.uniformlyLocallyNilpotentSubalgebra`. -/
@[simp, grind =]
theorem mem_uniformlyLocallyNilpotentSubalgebra_iff (Δ : Set (derivationLieAlgebra R B)) {x : B} :
    x ∈ uniformlyLocallyNilpotentSubalgebra Δ ↔
      ∃ n > 0, ∀ w : List (Module.End R B),
        (∀ F ∈ w, F ∈ Subtype.val '' Δ) → w.length = n → w.prod x = 0 :=
  Iff.rfl

/-- `uniformlyLocallyNilpotentSubalgebra Δ = ⊤` if and only if `Subtype.val '' Δ` is uniformly
locally nilpotent. -/
theorem uniformlyLocallyNilpotentSubalgebra_eq_top_iff (Δ : Set (derivationLieAlgebra R B)) :
    uniformlyLocallyNilpotentSubalgebra Δ = ⊤ ↔
      Module.End.IsUniformlyLocallyNilpotentSet (Subtype.val '' Δ) := by
  simp [SetLike.ext_iff, Module.End.isUniformlyLocallyNilpotentSet_iff]

/-- Generator criterion for uniform local nilpotency of derivations. -/
theorem isUniformlyLocallyNilpotentSet_iff_of_adjoin_eq_top
    (Δ : Set (derivationLieAlgebra R B)) {S : Set B} (hS : Algebra.adjoin R S = ⊤) :
    Module.End.IsUniformlyLocallyNilpotentSet (Subtype.val '' Δ) ↔
      ∀ x ∈ S, x ∈ uniformlyLocallyNilpotentSubalgebra Δ := by
  rw [← uniformlyLocallyNilpotentSubalgebra_eq_top_iff]
  constructor
  · intro htop x _
    rw [htop]
    trivial
  · intro h
    rw [eq_top_iff, ← hS]
    exact Algebra.adjoin_le h

private theorem prefixWord_prod_eq_zero_of_le (D : ℕ → Module.End R B) {m n : ℕ}
    (hmn : m ≤ n) {x : B} (hm : (Module.End.prefixWord D m).prod x = 0) :
    (Module.End.prefixWord D n).prod x = 0 := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hmn
    exact hm
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact hm
    · rw [Module.End.prefixWord_succ, List.prod_cons, mul_apply_eq_comp,
        ih (Nat.lt_succ_iff.mp hlt), map_zero]

/-- Reversed prefix boolean-filter subword of `D : ℕ → α` according to `b : ℕ → Bool` and target
value `side : Bool`: keeps `D i` (for `i < n`, ordered newest-first) whenever `b i = side`. -/
private def maskPrefixWord {α : Type*} (D : ℕ → α) (b : ℕ → Bool) (side : Bool) : ℕ → List α
  | 0 => []
  | n + 1 =>
    if b n = side then D n :: maskPrefixWord D b side n else maskPrefixWord D b side n

private theorem map_val_maskPrefixWord (D' : ℕ → derivationLieAlgebra R B)
    (D : ℕ → Module.End R B) (hD : ∀ i, (D' i : Module.End R B) = D i)
    (b : ℕ → Bool) (side : Bool) (n : ℕ) :
    (maskPrefixWord D' b side n).map Subtype.val = maskPrefixWord D b side n := by
  induction n with
  | zero => rfl
  | succ m ihm =>
    simp only [maskPrefixWord]
    split_ifs <;> simp [hD m, ihm]

private theorem leftSubword_prefixWord_eq_maskPrefixWord {α : Type*} (D : ℕ → α)
    (b : ℕ → Bool) (n : ℕ) :
    leftSubword (Module.End.prefixWord D n)
      (fun j : Fin (Module.End.prefixWord D n).length ↦ b (n - 1 - j.val)) =
      maskPrefixWord D b false n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hsucc : (fun i : Fin (Module.End.prefixWord D n).length ↦
        b (n + 1 - 1 - (i.succ : Fin (D n :: Module.End.prefixWord D n).length).val)) =
        fun j : Fin (Module.End.prefixWord D n).length ↦ b (n - 1 - j.val) := by
      funext j
      congr 1
      change n + 1 - 1 - (j.val + 1) = n - 1 - j.val
      omega
    cases hbn : b n
    · simp only [Module.End.prefixWord_succ, maskPrefixWord, hbn, ↓reduceIte]
      rw [leftSubword_cons_false (D n) (Module.End.prefixWord D n)
        (fun j ↦ b (n + 1 - 1 - j.val)) (by simpa using hbn)]
      rw [hsucc, ih]
    · simp only [Module.End.prefixWord_succ, maskPrefixWord, hbn, reduceCtorEq, ↓reduceIte]
      rw [leftSubword_cons_true (D n) (Module.End.prefixWord D n)
        (fun j ↦ b (n + 1 - 1 - j.val)) (by simpa using hbn)]
      rw [hsucc, ih]

private theorem rightSubword_prefixWord_eq_maskPrefixWord {α : Type*} (D : ℕ → α)
    (b : ℕ → Bool) (n : ℕ) :
    rightSubword (Module.End.prefixWord D n)
      (fun j : Fin (Module.End.prefixWord D n).length ↦ b (n - 1 - j.val)) =
      maskPrefixWord D b true n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hsucc : (fun i : Fin (Module.End.prefixWord D n).length ↦
        b (n + 1 - 1 - (i.succ : Fin (D n :: Module.End.prefixWord D n).length).val)) =
        fun j : Fin (Module.End.prefixWord D n).length ↦ b (n - 1 - j.val) := by
      funext j
      congr 1
      change n + 1 - 1 - (j.val + 1) = n - 1 - j.val
      omega
    cases hbn : b n
    · simp only [Module.End.prefixWord_succ, maskPrefixWord, hbn, reduceCtorEq, ↓reduceIte]
      rw [rightSubword_cons_false (D n) (Module.End.prefixWord D n)
        (fun j ↦ b (n + 1 - 1 - j.val)) (by simpa using hbn)]
      rw [hsucc, ih]
    · simp only [Module.End.prefixWord_succ, maskPrefixWord, hbn, ↓reduceIte]
      rw [rightSubword_cons_true (D n) (Module.End.prefixWord D n)
        (fun j ↦ b (n + 1 - 1 - j.val)) (by simpa using hbn)]
      rw [hsucc, ih]

private theorem maskPrefixWord_eq_of_eqOn {α : Type*} (D : ℕ → α) {b₁ b₂ : ℕ → Bool}
    (side : Bool) {n : ℕ} (h : ∀ i < n, b₁ i = b₂ i) :
    maskPrefixWord D b₁ side n = maskPrefixWord D b₂ side n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [maskPrefixWord, h n (Nat.lt_succ_self n),
      ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)]

private theorem maskPrefixWord_prod_eq_zero_of_le (D : ℕ → Module.End R B) (b : ℕ → Bool)
    (side : Bool) {m n : ℕ} (hmn : m ≤ n) {x : B}
    (hm : (maskPrefixWord D b side m).prod x = 0) :
    (maskPrefixWord D b side n).prod x = 0 := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hmn
    exact hm
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact hm
    · simp only [maskPrefixWord]
      split_ifs
      · rw [List.prod_cons, mul_apply_eq_comp, ih (Nat.lt_succ_iff.mp hlt), map_zero]
      · exact ih (Nat.lt_succ_iff.mp hlt)

/-- Auxiliary lemma: given a sequence `D : ℕ → End R B` in `Δ` and an infinite boolean sequence
`b : ℕ → Bool`, if `b i = side` holds for infinitely many `i`, then `maskPrefixWord D b side`
eventually annihilates any locally nilpotent element `x`. -/
private theorem exists_maskPrefixWord_eq_zero_of_infinite {Δ : Set (derivationLieAlgebra R B)}
    {x : B}
    (hx : ∀ E : ℕ → Module.End R B, (∀ i, E i ∈ Subtype.val '' Δ) →
      ∃ n > 0, (Module.End.prefixWord E n).prod x = 0)
    (D : ℕ → Module.End R B) (hD : ∀ i, D i ∈ Subtype.val '' Δ)
    (b : ℕ → Bool) (side : Bool) (hinf : {i : ℕ | b i = side}.Infinite) :
    ∃ n : ℕ, (maskPrefixWord D b side n).prod x = 0 := by
  classical
  have hnext_ex : ∀ k : ℕ, ∃ m, k ≤ m ∧ b m = side := fun k ↦ by
    obtain ⟨m, hm, hmk⟩ := hinf.exists_gt k
    exact ⟨m, le_of_lt hmk, hm⟩
  let nextIdx : ℕ → ℕ := fun k ↦ Nat.find (hnext_ex k)
  have hnext_le : ∀ k, k ≤ nextIdx k := fun k ↦ (Nat.find_spec (hnext_ex k)).1
  have hnext_eq : ∀ k, b (nextIdx k) = side := fun k ↦ (Nat.find_spec (hnext_ex k)).2
  have hnext_min : ∀ k j, k ≤ j → j < nextIdx k → b j ≠ side := fun k j hkj hj hbj ↦
    Nat.find_min (hnext_ex k) hj ⟨hkj, hbj⟩
  let idx : ℕ → ℕ := Nat.rec (nextIdx 0) fun _ prev ↦ nextIdx (prev + 1)
  have hidx_zero : idx 0 = nextIdx 0 := rfl
  have hidx_succ : ∀ r, idx (r + 1) = nextIdx (idx r + 1) := fun _ ↦ rfl
  have hidx_eq : ∀ r, b (idx r) = side := fun r ↦ by
    cases r with
    | zero => exact hnext_eq 0
    | succ r => exact hnext_eq (idx r + 1)
  have hgap : ∀ {l u : ℕ}, l ≤ u → (∀ j, l ≤ j → j < u → b j ≠ side) →
      maskPrefixWord D b side u = maskPrefixWord D b side l := by
    intro l u hlu hno
    induction u with
    | zero =>
      obtain rfl := Nat.eq_zero_of_le_zero hlu
      rfl
    | succ u ih =>
      rcases Nat.eq_or_lt_of_le hlu with rfl | hlt
      · rfl
      · have hu : b u ≠ side := hno u (Nat.lt_succ_iff.mp hlt) (Nat.lt_succ_self u)
        simp only [maskPrefixWord, hu, ↓reduceIte]
        exact ih (Nat.lt_succ_iff.mp hlt) fun j hlj hju ↦
          hno j hlj (Nat.lt_succ_of_lt hju)
  have hmask_eq : ∀ r : ℕ,
      maskPrefixWord D b side (idx r + 1) =
        Module.End.prefixWord (fun k ↦ D (idx k)) (r + 1) := by
    intro r
    induction r with
    | zero =>
      simp only [maskPrefixWord, hidx_eq 0, ↓reduceIte, Module.End.prefixWord_succ,
        Module.End.prefixWord_zero]
      rw [hidx_zero, hgap (Nat.zero_le _) (fun j _ hj ↦ hnext_min 0 j (Nat.zero_le j) hj)]
      rfl
    | succ r ih =>
      rw [Module.End.prefixWord_succ]
      simp only [maskPrefixWord, hidx_eq (r + 1), ↓reduceIte]
      have hge : idx r + 1 ≤ idx (r + 1) := hnext_le (idx r + 1)
      rw [hgap hge (fun j hj1 hj2 ↦ hnext_min (idx r + 1) j hj1 (by simpa [hidx_succ] using hj2)),
        ih]
  obtain ⟨m, hmpos, hm0⟩ := hx (fun k ↦ D (idx k)) fun k ↦ hD (idx k)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
  refine ⟨idx r + 1, ?_⟩
  rw [hmask_eq r]
  exact hm0

/-- The locally nilpotent elements for a set of derivations $\Delta \subseteq \mathrm{Der}_R(B)$
form a unital $R$-subalgebra `Subalgebra R B`. -/
@[expose] def locallyNilpotentSubalgebra (Δ : Set (derivationLieAlgebra R B)) : Subalgebra R B where
  carrier := {x : B | ∀ D : ℕ → Module.End R B,
    (∀ i, D i ∈ Subtype.val '' Δ) → ∃ n > 0, (Module.End.prefixWord D n).prod x = 0}
  one_mem' := fun D hD ↦ by
    obtain ⟨d, -, hd⟩ := hD 0
    refine ⟨1, Nat.one_pos, ?_⟩
    simp [← hd]
  zero_mem' := fun D _ ↦ ⟨1, Nat.one_pos, map_zero _⟩
  add_mem' := by
    intro a b ha hb D hD
    obtain ⟨na, hna, hpa⟩ := ha D hD
    obtain ⟨nb, hnb, hpb⟩ := hb D hD
    refine ⟨max na nb, lt_of_lt_of_le hna (le_max_left na nb), ?_⟩
    rw [map_add,
      prefixWord_prod_eq_zero_of_le D (le_max_left na nb) hpa,
      prefixWord_prod_eq_zero_of_le D (le_max_right na nb) hpb, add_zero]
  algebraMap_mem' r := fun D hD ↦ by
    obtain ⟨d, -, hd⟩ := hD 0
    refine ⟨1, Nat.one_pos, ?_⟩
    simp [← hd]
  mul_mem' := by
    classical
    intro a b ha hb D hD
    by_contra hnot
    push Not at hnot
    choose D' hD'Δ hD'val using hD
    let T : List Bool → Prop := fun p ↦
      (maskPrefixWord D (fun i ↦ p.getD i false) false p.length).prod a ≠ 0 ∧
      (maskPrefixWord D (fun i ↦ p.getD i false) true p.length).prod b ≠ 0
    have hmap_prefix : ∀ m : ℕ,
        (Module.End.prefixWord D' m).map Subtype.val = Module.End.prefixWord D m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [Module.End.prefixWord_succ, List.map_cons, hD'val m, ihm, Module.End.prefixWord_succ]
    have hT_nonempty : ∀ n : ℕ, ∃ p : List Bool, p.length = n ∧ T p := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · refine ⟨[], rfl, ?_, ?_⟩
        · intro ha0
          have h1 := hnot 1 Nat.one_pos
          simp only [Module.End.prefixWord_succ, Module.End.prefixWord_zero, List.prod_cons,
            List.prod_nil, mul_one, ← hD'val 0, TauCeti.derivationLieAlgebra.leibniz] at h1
          have ha0' : a = 0 := by simpa [maskPrefixWord] using ha0
          simp [ha0'] at h1
        · intro hb0
          have h1 := hnot 1 Nat.one_pos
          simp only [Module.End.prefixWord_succ, Module.End.prefixWord_zero, List.prod_cons,
            List.prod_nil, mul_one, ← hD'val 0, TauCeti.derivationLieAlgebra.leibniz] at h1
          have hb0' : b = 0 := by simpa [maskPrefixWord] using hb0
          simp [hb0'] at h1
      · have hne : (Module.End.prefixWord D n).prod (a * b) ≠ 0 := hnot n hnpos
        rw [← hmap_prefix n, word_prod_mul_eq_sum] at hne
        obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        let p : List Bool := List.ofFn fun i : Fin n ↦
          c ⟨n - 1 - i.val, by simp; omega⟩
        have hplen : p.length = n := by simp [p]
        have hget : ∀ j : Fin (Module.End.prefixWord D' n).length,
            p.getD (n - 1 - j.val) false = c j := by
          intro j
          have hj : j.val < n := by simpa using j.isLt
          have hidx : n - 1 - j.val < p.length := by rw [hplen]; omega
          rw [List.getD_eq_getElem _ _ hidx]
          simp only [p, List.getElem_ofFn]
          congr 1
          apply Fin.ext
          dsimp only
          omega
        have hc_eq : c = fun j : Fin (Module.End.prefixWord D' n).length ↦
            p.getD (n - 1 - j.val) false := funext fun j ↦ (hget j).symm
        have hleft_map : ((leftSubword (Module.End.prefixWord D' n) c).map Subtype.val) =
            maskPrefixWord D (fun i ↦ p.getD i false) false n := by
          rw [hc_eq, leftSubword_prefixWord_eq_maskPrefixWord D' (fun i ↦ p.getD i false) n]
          exact map_val_maskPrefixWord D' D hD'val _ false n
        have hright_map : ((rightSubword (Module.End.prefixWord D' n) c).map Subtype.val) =
            maskPrefixWord D (fun i ↦ p.getD i false) true n := by
          rw [hc_eq, rightSubword_prefixWord_eq_maskPrefixWord D' (fun i ↦ p.getD i false) n]
          exact map_val_maskPrefixWord D' D hD'val _ true n
        rw [hleft_map, hright_map] at hc
        refine ⟨p, hplen, ?_, ?_⟩
        · rw [hplen]; exact left_ne_zero_of_mul hc
        · rw [hplen]; exact right_ne_zero_of_mul hc
    let Good : List Bool → Prop := fun p ↦
      ∀ k : ℕ, ∃ q : List Bool, q.length = k ∧ T (p ++ q)
    have hGood_nil : Good [] := fun k ↦ by
      simpa using hT_nonempty k
    have hGood_step : ∀ p : List Bool, Good p → ∃ bit : Bool, Good (p ++ [bit]) := by
      intro p hp
      by_contra hboth
      push Not at hboth
      have hF : ¬ Good (p ++ [false]) := hboth false
      have hT : ¬ Good (p ++ [true]) := hboth true
      dsimp only [Good] at hF hT
      push Not at hF hT
      obtain ⟨kF, hkF⟩ := hF
      obtain ⟨kT, hkT⟩ := hT
      obtain ⟨q, hqlen, hqT⟩ := hp (max kF kT + 1)
      cases q with
      | nil => simp at hqlen
      | cons bit q' =>
        have hq'len : q'.length = max kF kT := by simpa using hqlen
        have hsub : ∀ {r₁ r₂ : List Bool}, T (r₁ ++ r₂) → T r₁ := by
          intro r₁ r₂ hr
          have hlen12 : r₁.length ≤ (r₁ ++ r₂).length := by simp
          have heqOn : ∀ i < r₁.length,
              (r₁ ++ r₂).getD i false = r₁.getD i false := fun i hi ↦ by
            rw [List.getD_eq_getElem _ _ (Nat.lt_of_lt_of_le hi hlen12),
              List.getD_eq_getElem _ _ hi, List.getElem_append_left hi]
          refine ⟨fun h0 ↦ hr.1 ?_, fun h0 ↦ hr.2 ?_⟩
          · rw [← maskPrefixWord_eq_of_eqOn D false heqOn] at h0
            exact maskPrefixWord_prod_eq_zero_of_le D _ false hlen12 h0
          · rw [← maskPrefixWord_eq_of_eqOn D true heqOn] at h0
            exact maskPrefixWord_prod_eq_zero_of_le D _ true hlen12 h0
        cases bit
        · have htake : T ((p ++ [false]) ++ q'.take kF) := by
            have heq : p ++ (false :: q') = ((p ++ [false]) ++ q'.take kF) ++ q'.drop kF := by
              simp [List.append_assoc]
            rw [heq] at hqT
            exact hsub hqT
          exact hkF (q'.take kF)
            (by rw [List.length_take, hq'len]; exact Nat.min_eq_left (le_max_left _ _)) htake
        · have htake : T ((p ++ [true]) ++ q'.take kT) := by
            have heq : p ++ (true :: q') = ((p ++ [true]) ++ q'.take kT) ++ q'.drop kT := by
              simp [List.append_assoc]
            rw [heq] at hqT
            exact hsub hqT
          exact hkT (q'.take kT)
            (by rw [List.length_take, hq'len]; exact Nat.min_eq_left (le_max_right _ _)) htake
    let seq : ℕ → Σ' p : List Bool, Good p := Nat.rec ⟨[], hGood_nil⟩ fun _ prev ↦
      let bit := Classical.choose (hGood_step prev.1 prev.2)
      ⟨prev.1 ++ [bit], Classical.choose_spec (hGood_step prev.1 prev.2)⟩
    have hseq_len : ∀ n : ℕ, (seq n).1.length = n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp [seq, ih]
    let mask : ℕ → Bool := fun n ↦ Classical.choose (hGood_step (seq n).1 (seq n).2)
    have hseq_succ : ∀ n : ℕ, (seq (n + 1)).1 = (seq n).1 ++ [mask n] := fun _ ↦ rfl
    have hseq_getD : ∀ n i, i < n → (seq n).1.getD i false = mask i := by
      intro n
      induction n with
      | zero => intro i hi; omega
      | succ n ih =>
        intro i hi
        have hlen : (seq n).1.length = n := hseq_len n
        rw [hseq_succ n]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · have hi' : i < (seq n).1.length := by omega
          have hi'' : i < ((seq n).1 ++ [mask n]).length := by simp [hlen]; omega
          rw [List.getD_eq_getElem _ _ hi'', List.getElem_append_left hi',
            ← List.getD_eq_getElem _ _ hi']
          exact ih i hlt
        · have hi'' : i < ((seq i).1 ++ [mask i]).length := by simp [hlen]
          rw [List.getD_eq_getElem _ _ hi'', List.getElem_append_right (by omega)]
          simp [hlen]
    have hmask_ne : ∀ n : ℕ,
        (maskPrefixWord D mask false n).prod a ≠ 0 ∧
        (maskPrefixWord D mask true n).prod b ≠ 0 := by
      intro n
      obtain ⟨q, hq0, hqT⟩ := (seq n).2 0
      cases q with
      | cons _ _ => simp at hq0
      | nil =>
        rw [List.append_nil] at hqT
        dsimp only [T] at hqT
        rw [hseq_len n] at hqT
        have hL : maskPrefixWord D (fun i ↦ (seq n).1.getD i false) false n =
            maskPrefixWord D mask false n :=
          maskPrefixWord_eq_of_eqOn D false fun i hi ↦ hseq_getD n i hi
        have hR : maskPrefixWord D (fun i ↦ (seq n).1.getD i false) true n =
            maskPrefixWord D mask true n :=
          maskPrefixWord_eq_of_eqOn D true fun i hi ↦ hseq_getD n i hi
        rwa [hL, hR] at hqT
    have hinf_or : {i : ℕ | mask i = false}.Infinite ∨ {i : ℕ | mask i = true}.Infinite := by
      by_contra hboth
      push Not at hboth
      have hunion : ({i : ℕ | mask i = false} ∪ {i : ℕ | mask i = true}).Finite :=
        hboth.1.union hboth.2
      have huniv : ({i : ℕ | mask i = false} ∪ {i : ℕ | mask i = true}) = Set.univ := by
        ext i
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        cases mask i <;> simp
      rw [huniv] at hunion
      exact Set.infinite_univ hunion
    have hDmem : ∀ i, D i ∈ Subtype.val '' Δ := fun i ↦ ⟨D' i, hD'Δ i, hD'val i⟩
    rcases hinf_or with hinfF | hinfT
    · obtain ⟨n, hn⟩ := exists_maskPrefixWord_eq_zero_of_infinite ha D hDmem mask false hinfF
      exact (hmask_ne n).1 hn
    · obtain ⟨n, hn⟩ := exists_maskPrefixWord_eq_zero_of_infinite hb D hDmem mask true hinfT
      exact (hmask_ne n).2 hn

/-- Explicit definitional unfolding of `TauCeti.derivationLieAlgebra.locallyNilpotentSubalgebra`. -/
theorem locallyNilpotentSubalgebra_def (Δ : Set (derivationLieAlgebra R B)) :
    (locallyNilpotentSubalgebra Δ : Set B) =
      {x : B | ∀ D : ℕ → Module.End R B,
        (∀ i, D i ∈ Subtype.val '' Δ) → ∃ n > 0, (Module.End.prefixWord D n).prod x = 0} :=
  rfl

/-- Membership criterion for `TauCeti.derivationLieAlgebra.locallyNilpotentSubalgebra`. -/
@[simp, grind =]
theorem mem_locallyNilpotentSubalgebra_iff (Δ : Set (derivationLieAlgebra R B)) {x : B} :
    x ∈ locallyNilpotentSubalgebra Δ ↔
      ∀ D : ℕ → Module.End R B,
        (∀ i, D i ∈ Subtype.val '' Δ) → ∃ n > 0, (Module.End.prefixWord D n).prod x = 0 :=
  Iff.rfl

/-- `locallyNilpotentSubalgebra Δ = ⊤` if and only if `Subtype.val '' Δ` is locally nilpotent. -/
theorem locallyNilpotentSubalgebra_eq_top_iff (Δ : Set (derivationLieAlgebra R B)) :
    locallyNilpotentSubalgebra Δ = ⊤ ↔ Module.End.IsLocallyNilpotentSet (Subtype.val '' Δ) := by
  simp [SetLike.ext_iff, Module.End.isLocallyNilpotentSet_iff]

/-- Generator criterion for local nilpotency of derivations. -/
theorem isLocallyNilpotentSet_iff_of_adjoin_eq_top (Δ : Set (derivationLieAlgebra R B))
    {S : Set B} (hS : Algebra.adjoin R S = ⊤) :
    Module.End.IsLocallyNilpotentSet (Subtype.val '' Δ) ↔
      ∀ x ∈ S, x ∈ locallyNilpotentSubalgebra Δ := by
  rw [← locallyNilpotentSubalgebra_eq_top_iff]
  constructor
  · intro htop x _
    rw [htop]
    trivial
  · intro h
    rw [eq_top_iff, ← hS]
    exact Algebra.adjoin_le h

end AssociativeUnital

end TauCeti.derivationLieAlgebra

/-! ### 3. Specializations to commutative `Derivation R B B` -/

namespace Derivation

section CommRing

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

private theorem image_toLinearMap_eq (Δ : Set (Derivation R B B)) :
    (fun D : Derivation R B B ↦ (D : Module.End R B)) '' Δ =
      Subtype.val '' (TauCeti.derivationEquivDerivationLieAlgebra '' Δ) := by
  ext F
  simp only [Set.mem_image, exists_exists_and_eq_and]
  refine exists_congr fun D ↦ and_congr_right fun _ ↦ ?_
  have hD : (TauCeti.derivationEquivDerivationLieAlgebra D : Module.End R B) =
      (D : Module.End R B) := by
    ext x
    exact TauCeti.derivationEquivDerivationLieAlgebra_apply D x
  rw [hD]

/-- The locally finite elements for a set of commutative derivations
$\Delta \subseteq \mathrm{Der}_R(B)$ form a unital $R$-subalgebra `Subalgebra R B`. -/
@[expose] def locfinSubalgebra (Δ : Set (Derivation R B B)) : Subalgebra R B :=
  TauCeti.derivationLieAlgebra.locfinSubalgebra
    (TauCeti.derivationEquivDerivationLieAlgebra '' Δ)

/-- Explicit definitional unfolding of `Derivation.locfinSubalgebra`. -/
theorem locfinSubalgebra_def (Δ : Set (Derivation R B B)) :
    (locfinSubalgebra Δ).toSubmodule =
      Module.End.locfinSubmodule B ((fun D : Derivation R B B ↦ (D : Module.End R B)) '' Δ) := by
  rw [locfinSubalgebra, TauCeti.derivationLieAlgebra.locfinSubalgebra_def, image_toLinearMap_eq]

/-- Membership criterion for `Derivation.locfinSubalgebra`. -/
@[simp, grind =]
theorem mem_locfinSubalgebra_iff (Δ : Set (Derivation R B B)) {x : B} :
    x ∈ locfinSubalgebra Δ ↔
      x ∈ Module.End.locfinSubmodule B
        ((fun D : Derivation R B B ↦ (D : Module.End R B)) '' Δ) := by
  rw [← locfinSubalgebra_def]
  rfl

/-- `Derivation.locfinSubalgebra Δ = ⊤` if and only if the image of `Δ` in `Module.End R B` is
locally finite. -/
theorem locfinSubalgebra_eq_top_iff (Δ : Set (Derivation R B B)) :
    locfinSubalgebra Δ = ⊤ ↔
      Module.End.IsLocallyFiniteSet ((fun D : Derivation R B B ↦ (D : Module.End R B)) '' Δ) := by
  rw [locfinSubalgebra, TauCeti.derivationLieAlgebra.locfinSubalgebra_eq_top_iff,
    image_toLinearMap_eq]

/-- Generator criterion for local finiteness of a set of commutative derivations. -/
theorem isLocallyFiniteSet_iff_of_adjoin_eq_top (Δ : Set (Derivation R B B)) {S : Set B}
    (hS : Algebra.adjoin R S = ⊤) :
    Module.End.IsLocallyFiniteSet ((fun D : Derivation R B B ↦ (D : Module.End R B)) '' Δ) ↔
      ∀ x ∈ S, x ∈ locfinSubalgebra Δ := by
  rw [image_toLinearMap_eq]
  exact TauCeti.derivationLieAlgebra.isLocallyFiniteSet_iff_of_adjoin_eq_top _ hS

/-- The uniformly locally nilpotent elements for a set of commutative derivations
$\Delta \subseteq \mathrm{Der}_R(B)$ form a unital $R$-subalgebra `Subalgebra R B`. -/
@[expose] def uniformlyLocallyNilpotentSubalgebra (Δ : Set (Derivation R B B)) : Subalgebra R B :=
  TauCeti.derivationLieAlgebra.uniformlyLocallyNilpotentSubalgebra
    (TauCeti.derivationEquivDerivationLieAlgebra '' Δ)

/-- Explicit definitional unfolding of `Derivation.uniformlyLocallyNilpotentSubalgebra`. -/
theorem uniformlyLocallyNilpotentSubalgebra_def (Δ : Set (Derivation R B B)) :
    (uniformlyLocallyNilpotentSubalgebra Δ : Set B) =
      {x : B | ∃ n > 0, ∀ w : List (Module.End R B),
        (∀ F ∈ w, F ∈ (fun D : Derivation R B B ↦ (D : Module.End R B)) '' Δ) →
        w.length = n → w.prod x = 0} := by
  rw [uniformlyLocallyNilpotentSubalgebra,
    TauCeti.derivationLieAlgebra.uniformlyLocallyNilpotentSubalgebra_def, image_toLinearMap_eq]

/-- Membership criterion for `Derivation.uniformlyLocallyNilpotentSubalgebra`. -/
@[simp, grind =]
theorem mem_uniformlyLocallyNilpotentSubalgebra_iff (Δ : Set (Derivation R B B)) {x : B} :
    x ∈ uniformlyLocallyNilpotentSubalgebra Δ ↔
      ∃ n > 0, ∀ w : List (Module.End R B),
        (∀ F ∈ w, F ∈ (fun D : Derivation R B B ↦ (D : Module.End R B)) '' Δ) →
        w.length = n → w.prod x = 0 := by
  rw [← SetLike.mem_coe, uniformlyLocallyNilpotentSubalgebra_def]
  rfl

/-- `Derivation.uniformlyLocallyNilpotentSubalgebra Δ = ⊤` if and only if the image of `Δ` in
`Module.End R B` is uniformly locally nilpotent. -/
theorem uniformlyLocallyNilpotentSubalgebra_eq_top_iff (Δ : Set (Derivation R B B)) :
    uniformlyLocallyNilpotentSubalgebra Δ = ⊤ ↔
      Module.End.IsUniformlyLocallyNilpotentSet
        ((fun D : Derivation R B B ↦ (D : Module.End R B)) '' Δ) := by
  rw [uniformlyLocallyNilpotentSubalgebra,
    TauCeti.derivationLieAlgebra.uniformlyLocallyNilpotentSubalgebra_eq_top_iff,
    image_toLinearMap_eq]

/-- Generator criterion for uniform local nilpotency of a set of commutative derivations. -/
theorem isUniformlyLocallyNilpotentSet_iff_of_adjoin_eq_top (Δ : Set (Derivation R B B))
    {S : Set B} (hS : Algebra.adjoin R S = ⊤) :
    Module.End.IsUniformlyLocallyNilpotentSet
        ((fun D : Derivation R B B ↦ (D : Module.End R B)) '' Δ) ↔
      ∀ x ∈ S, x ∈ uniformlyLocallyNilpotentSubalgebra Δ := by
  rw [image_toLinearMap_eq]
  exact TauCeti.derivationLieAlgebra.isUniformlyLocallyNilpotentSet_iff_of_adjoin_eq_top _ hS

/-- The locally nilpotent elements for a set of commutative derivations
$\Delta \subseteq \mathrm{Der}_R(B)$ form a unital $R$-subalgebra `Subalgebra R B`. -/
@[expose] def locallyNilpotentSetSubalgebra (Δ : Set (Derivation R B B)) : Subalgebra R B :=
  TauCeti.derivationLieAlgebra.locallyNilpotentSubalgebra
    (TauCeti.derivationEquivDerivationLieAlgebra '' Δ)

/-- Explicit definitional unfolding of `Derivation.locallyNilpotentSetSubalgebra`. -/
theorem locallyNilpotentSetSubalgebra_def (Δ : Set (Derivation R B B)) :
    (locallyNilpotentSetSubalgebra Δ : Set B) =
      {x : B | ∀ D : ℕ → Module.End R B,
        (∀ i, D i ∈ (fun D : Derivation R B B ↦ (D : Module.End R B)) '' Δ) →
        ∃ n > 0, (Module.End.prefixWord D n).prod x = 0} := by
  rw [locallyNilpotentSetSubalgebra,
    TauCeti.derivationLieAlgebra.locallyNilpotentSubalgebra_def, image_toLinearMap_eq]

/-- Membership criterion for `Derivation.locallyNilpotentSetSubalgebra`. -/
@[simp, grind =]
theorem mem_locallyNilpotentSetSubalgebra_iff (Δ : Set (Derivation R B B)) {x : B} :
    x ∈ locallyNilpotentSetSubalgebra Δ ↔
      ∀ D : ℕ → Module.End R B,
        (∀ i, D i ∈ (fun D : Derivation R B B ↦ (D : Module.End R B)) '' Δ) →
        ∃ n > 0, (Module.End.prefixWord D n).prod x = 0 := by
  rw [← SetLike.mem_coe, locallyNilpotentSetSubalgebra_def]
  rfl

/-- `Derivation.locallyNilpotentSetSubalgebra Δ = ⊤` if and only if the image of `Δ` in
`Module.End R B` is locally nilpotent. -/
theorem locallyNilpotentSetSubalgebra_eq_top_iff (Δ : Set (Derivation R B B)) :
    locallyNilpotentSetSubalgebra Δ = ⊤ ↔
      Module.End.IsLocallyNilpotentSet
        ((fun D : Derivation R B B ↦ (D : Module.End R B)) '' Δ) := by
  rw [locallyNilpotentSetSubalgebra,
    TauCeti.derivationLieAlgebra.locallyNilpotentSubalgebra_eq_top_iff, image_toLinearMap_eq]

/-- Generator criterion for local nilpotency of a set of commutative derivations. -/
theorem isLocallyNilpotentSet_iff_of_adjoin_eq_top (Δ : Set (Derivation R B B)) {S : Set B}
    (hS : Algebra.adjoin R S = ⊤) :
    Module.End.IsLocallyNilpotentSet
        ((fun D : Derivation R B B ↦ (D : Module.End R B)) '' Δ) ↔
      ∀ x ∈ S, x ∈ locallyNilpotentSetSubalgebra Δ := by
  rw [image_toLinearMap_eq]
  exact TauCeti.derivationLieAlgebra.isLocallyNilpotentSet_iff_of_adjoin_eq_top _ hS

end CommRing

end Derivation
