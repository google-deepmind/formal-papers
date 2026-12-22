module

public import PaperLib.InformationTheory.IndexCoding.Generalized
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Pliable and Very-Pliable Index Coding

This module develops the general theory of pliable and very-pliable (VP) index coding over
arbitrary finite alphabets:

1. **Problem instances and encodings** (`InformationTheory.IsProperReceiverSet`,
   `InformationTheory.IsVPEncoding`, `InformationTheory.IsPliableEncoding`,
   `InformationTheory.toGenIndexCoding`, `InformationTheory.IsPliableEncoding.pi`):
   proper receiver sets $H \subsetneq [m]$, VP encodings whose decoded coordinate may vary with
   the broadcast and side information, pliable encodings with fixed per-receiver target coordinates,
   transport along alphabet/codomain equivalences and injective post-compositions, equivalence to
   loopless `GenIndexCoding` instances, and parallel product encodings for pliable codes.
2. **Valid fibers and confusion characterization** (`InformationTheory.IsVPValidFiber`,
   `InformationTheory.isVPEncoding_iff_forall_isVPValidFiber`,
   `InformationTheory.isPliableEncoding_iff_forall_eq_of_eq_sideInfo`,
   `InformationTheory.card_le_pow_sub_one_of_isVPValidFiber`):
   fiber-validity characterization of VP encodings and the counting bound $|S| \le |\Sigma|^{m-1}$
   for every VP-valid fiber $S$.
3. **Minimum broadcast size, rates, and optimal/asymptotic limits**
   (`InformationTheory.vpMinSize`, `InformationTheory.pliableMinSize`, `InformationTheory.vpRate`,
   `InformationTheory.pliableRate`, `InformationTheory.vpOptRate`,
   `InformationTheory.pliableOptRate`, `InformationTheory.vpAsympRate`,
   `InformationTheory.pliableAsympRate`):
   finite-alphabet minimum codeword counts, logarithmic rates $\alpha_k, \beta_k$, infimal rates
   $\alpha_*, \beta_*$, asymptotic $\liminf$ rates $\alpha_\infty, \beta_\infty$, and comparison
   inequalities.
4. **General lower bounds, asymptotic equality $\beta_* = \beta_\infty$, and singleton witnesses**
   (`InformationTheory.le_vpMinSize_of_nonempty`, `InformationTheory.one_le_vpRate`,
   `InformationTheory.tendsto_pliableRate_pliableOptRate`,
   `InformationTheory.pliableOptRate_eq_pliableAsympRate`,
   `InformationTheory.vpRate_pow_eq_one_of_pliableRate_eq_one`,
   `InformationTheory.singletonReceivers`):
   the general lower bound $\alpha_k \ge 1$, power amplification of rate-$1$ pliable codes to
   VP codes, convergence $\beta_k \to \beta_* = \beta_\infty$, exact rate $2$ for singleton
   receiver sets with $m \ge 3$, and concrete non-vacuity witnesses at $(m, k) = (3, 2)$ and
   $(m, k) = (2, 2)$.

## Main declarations

- `InformationTheory.IsProperReceiverSet`, `InformationTheory.IsVPEncoding`,
  `InformationTheory.IsPliableEncoding`, `InformationTheory.IsPliableEncoding.isVPEncoding`,
  `InformationTheory.isPliableEncoding_iff_exists_const_idx_isVPEncoding`,
  `InformationTheory.toGenIndexCoding`,
  `InformationTheory.isPliableEncoding_iff_exists_genIndexCoding`,
  `InformationTheory.IsPliableEncoding.pi`
- `InformationTheory.IsVPValidFiber`, `InformationTheory.isVPEncoding_iff_forall_isVPValidFiber`,
  `InformationTheory.isPliableEncoding_iff_forall_eq_of_eq_sideInfo`,
  `InformationTheory.card_le_pow_sub_one_of_isVPValidFiber`
- `InformationTheory.vpMinSize`, `InformationTheory.pliableMinSize`,
  `InformationTheory.vpRate`, `InformationTheory.pliableRate`,
  `InformationTheory.vpOptRate`, `InformationTheory.pliableOptRate`,
  `InformationTheory.vpAsympRate`, `InformationTheory.pliableAsympRate`
- `InformationTheory.le_vpMinSize_of_nonempty`, `InformationTheory.one_le_vpRate`,
  `InformationTheory.pliableMinSize_mono`, `InformationTheory.pliableMinSize_pow_le`,
  `InformationTheory.tendsto_pliableRate_pliableOptRate`,
  `InformationTheory.pliableOptRate_eq_pliableAsympRate`,
  `InformationTheory.vpRate_pow_eq_one_of_pliableRate_eq_one`,
  `InformationTheory.singletonReceivers`,
  `InformationTheory.pliableMinSize_singletonReceivers_eq`,
  `InformationTheory.pliableRate_singletonReceivers_eq`,
  `InformationTheory.pliableOptRate_singletonReceivers_eq`,
  `InformationTheory.pliableAsympRate_singletonReceivers_eq`,
  `InformationTheory.pliableRate_and_vpRate_singletonReceivers_three`,
  `InformationTheory.vpMinSize_and_pliableMinSize_singletonReceivers_two`

## References

* Lawrence Ong, Badri N. Vellambi, *Very Pliable Index Coding*, arXiv:2205.02614 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Function
open scoped Topology

namespace InformationTheory

/-! ### 1. Problem instances and encodings -/

section Encodings

/-- A receiver collection `U : Finset (Finset (Fin m))` is **proper** if no receiver already
possesses all `m` messages (`H ≠ Finset.univ`). -/
def IsProperReceiverSet {m : ℕ} (U : Finset (Finset (Fin m))) : Prop :=
  ∀ H ∈ U, H ≠ Finset.univ

/-- Definitional unfolding of `InformationTheory.IsProperReceiverSet`. -/
lemma isProperReceiverSet_def {m : ℕ} (U : Finset (Finset (Fin m))) :
    IsProperReceiverSet U = ∀ H ∈ U, H ≠ Finset.univ := rfl

/-- Logical characterization of `InformationTheory.IsProperReceiverSet`. -/
@[simp, grind =] theorem isProperReceiverSet_iff {m : ℕ} {U : Finset (Finset (Fin m))} :
    IsProperReceiverSet U ↔ ∀ H ∈ U, H ≠ Finset.univ := .rfl

private lemma exists_notMem_of_ne_univ {m : ℕ} {H : Finset (Fin m)} (hH : H ≠ Finset.univ) :
    ∃ i : Fin m, i ∉ H := by
  by_contra hnot; push Not at hnot
  exact hH (Finset.eq_univ_iff_forall.mpr hnot)

/-- Every receiver `H ∈ U` in a proper receiver set lacks at least one coordinate `i ∉ H`. -/
theorem IsProperReceiverSet.exists_notMem {m : ℕ} {U : Finset (Finset (Fin m))}
    (hU : IsProperReceiverSet U) {H : Finset (Fin m)} (hH : H ∈ U) :
    ∃ i : Fin m, i ∉ H :=
  exists_notMem_of_ne_univ (hU H hH)

/-- An encoding `enc : (Fin m → α) → β` is a **very-pliable (VP) index encoding** for `U` if
every receiver `H ∈ U` can choose a new coordinate `idx (b, s) ∉ H` and decode `x (idx (b, s))`
from the broadcast `b = enc x` and side information `s = x|_H`. -/
def IsVPEncoding {m : ℕ} (U : Finset (Finset (Fin m))) {α β : Type*}
    (enc : (Fin m → α) → β) : Prop :=
  ∀ H ∈ U, ∃ (idx : β × (H → α) → Fin m) (dec : β × (H → α) → α),
    (∀ b s, idx (b, s) ∉ H) ∧
      ∀ x : Fin m → α, dec (enc x, fun j : H ↦ x j.val) = x (idx (enc x, fun j : H ↦ x j.val))

/-- Definitional unfolding of `InformationTheory.IsVPEncoding`. -/
lemma isVPEncoding_def {m : ℕ} (U : Finset (Finset (Fin m))) {α β : Type*}
    (enc : (Fin m → α) → β) :
    IsVPEncoding U enc =
      ∀ H ∈ U, ∃ (idx : β × (H → α) → Fin m) (dec : β × (H → α) → α),
        (∀ b s, idx (b, s) ∉ H) ∧
          ∀ x : Fin m → α,
            dec (enc x, fun j : H ↦ x j.val) = x (idx (enc x, fun j : H ↦ x j.val)) := rfl

/-- Logical characterization of `InformationTheory.IsVPEncoding`. -/
@[grind =] theorem isVPEncoding_iff {m : ℕ} {U : Finset (Finset (Fin m))} {α β : Type*}
    {enc : (Fin m → α) → β} :
    IsVPEncoding U enc ↔
      ∀ H ∈ U, ∃ (idx : β × (H → α) → Fin m) (dec : β × (H → α) → α),
        (∀ b s, idx (b, s) ∉ H) ∧
          ∀ x : Fin m → α,
            dec (enc x, fun j : H ↦ x j.val) = x (idx (enc x, fun j : H ↦ x j.val)) := .rfl

/-- An encoding `enc : (Fin m → α) → β` is a **pliable index encoding** for `U` if every receiver
`H ∈ U` has a fixed target coordinate `i ∉ H` and a decoder recovering `x i` from `enc x` and
`x|_H`. -/
def IsPliableEncoding {m : ℕ} (U : Finset (Finset (Fin m))) {α β : Type*}
    (enc : (Fin m → α) → β) : Prop :=
  ∀ H ∈ U, ∃ (i : Fin m) (dec : β × (H → α) → α),
    i ∉ H ∧ ∀ x : Fin m → α, dec (enc x, fun j : H ↦ x j.val) = x i

/-- Definitional unfolding of `InformationTheory.IsPliableEncoding`. -/
lemma isPliableEncoding_def {m : ℕ} (U : Finset (Finset (Fin m))) {α β : Type*}
    (enc : (Fin m → α) → β) :
    IsPliableEncoding U enc =
      ∀ H ∈ U, ∃ (i : Fin m) (dec : β × (H → α) → α),
        i ∉ H ∧ ∀ x : Fin m → α, dec (enc x, fun j : H ↦ x j.val) = x i := rfl

/-- Logical characterization of `InformationTheory.IsPliableEncoding`. -/
@[grind =] theorem isPliableEncoding_iff {m : ℕ} {U : Finset (Finset (Fin m))} {α β : Type*}
    {enc : (Fin m → α) → β} :
    IsPliableEncoding U enc ↔
      ∀ H ∈ U, ∃ (i : Fin m) (dec : β × (H → α) → α),
        i ∉ H ∧ ∀ x : Fin m → α, dec (enc x, fun j : H ↦ x j.val) = x i := .rfl

/-- Every pliable index encoding is a very-pliable index encoding. -/
theorem IsPliableEncoding.isVPEncoding {m : ℕ} {U : Finset (Finset (Fin m))} {α β : Type*}
    {enc : (Fin m → α) → β} (h : IsPliableEncoding U enc) : IsVPEncoding U enc := by
  intro H hH
  obtain ⟨i, dec, hi, hdec⟩ := h H hH
  exact ⟨fun _ ↦ i, dec, fun _ _ ↦ hi, hdec⟩

/-- On nonempty alphabets and broadcast codomains, pliable encodings are precisely VP encodings
whose coordinate-selection functions `idx` are constant for each receiver. -/
theorem isPliableEncoding_iff_exists_const_idx_isVPEncoding {m : ℕ}
    {U : Finset (Finset (Fin m))} {α β : Type*} [Nonempty α] [Nonempty β]
    {enc : (Fin m → α) → β} :
    IsPliableEncoding U enc ↔
      ∀ H ∈ U, ∃ (idx : β × (H → α) → Fin m) (dec : β × (H → α) → α),
        (∃ i : Fin m, idx = fun _ ↦ i) ∧ (∀ b s, idx (b, s) ∉ H) ∧
          ∀ x : Fin m → α,
            dec (enc x, fun j : H ↦ x j.val) = x (idx (enc x, fun j : H ↦ x j.val)) := by
  constructor
  · intro h H hH
    obtain ⟨i, dec, hi, hdec⟩ := h H hH
    exact ⟨fun _ ↦ i, dec, ⟨i, rfl⟩, fun _ _ ↦ hi, hdec⟩
  · intro h H hH
    obtain ⟨idx, dec, ⟨i, rfl⟩, hnot, hdec⟩ := h H hH
    exact ⟨i, dec, hnot (Classical.arbitrary β) (fun _ ↦ Classical.arbitrary α), hdec⟩

/-- The identity encoding on `Fin m → α` is pliable for any proper receiver set `U`. -/
theorem isPliableEncoding_id {m : ℕ} {U : Finset (Finset (Fin m))}
    (hU : IsProperReceiverSet U) (α : Type*) :
    IsPliableEncoding U (id : (Fin m → α) → (Fin m → α)) := by
  intro H hH
  obtain ⟨i, hi⟩ := hU.exists_notMem hH
  exact ⟨i, fun p ↦ p.1 i, hi, fun _ ↦ rfl⟩

/-- The identity encoding on `Fin m → α` is a VP encoding for any proper receiver set `U`. -/
theorem isVPEncoding_id {m : ℕ} {U : Finset (Finset (Fin m))}
    (hU : IsProperReceiverSet U) (α : Type*) :
    IsVPEncoding U (id : (Fin m → α) → (Fin m → α)) :=
  (isPliableEncoding_id hU α).isVPEncoding

/-- Transport of `InformationTheory.IsVPEncoding` along alphabet and broadcast equivalences. -/
theorem isVPEncoding_comp_equiv {m : ℕ} {U : Finset (Finset (Fin m))} {α₁ α₂ β₁ β₂ : Type*}
    (e₁ : α₁ ≃ α₂) (e₂ : β₁ ≃ β₂) {enc : (Fin m → α₁) → β₁} :
    IsVPEncoding U (fun y : Fin m → α₂ ↦ e₂ (enc (e₁.symm ∘ y))) ↔ IsVPEncoding U enc := by
  constructor
  · intro h H hH
    obtain ⟨idx, dec, hidx, hdec⟩ := h H hH
    refine ⟨fun p ↦ idx (e₂ p.1, fun u ↦ e₁ (p.2 u)),
      fun p ↦ e₁.symm (dec (e₂ p.1, fun u ↦ e₁ (p.2 u))),
      fun b s ↦ hidx (e₂ b) (fun u ↦ e₁ (s u)), fun x ↦ ?_⟩
    have hx := hdec (e₁ ∘ x)
    have hcomp : e₁.symm ∘ (e₁ ∘ x) = x := by ext v; simp
    have hres : (fun j : H ↦ (e₁ ∘ x) j.val) = (fun u : H ↦ e₁ (x u.val)) := rfl
    dsimp only at hx; rw [hcomp, hres] at hx
    dsimp only; rw [hx]; simp
  · intro h H hH
    obtain ⟨idx, dec, hidx, hdec⟩ := h H hH
    refine ⟨fun p ↦ idx (e₂.symm p.1, fun u ↦ e₁.symm (p.2 u)),
      fun p ↦ e₁ (dec (e₂.symm p.1, fun u ↦ e₁.symm (p.2 u))),
      fun b s ↦ hidx (e₂.symm b) (fun u ↦ e₁.symm (s u)), fun y ↦ ?_⟩
    have hx := hdec (e₁.symm ∘ y)
    have hres : (fun j : H ↦ (e₁.symm ∘ y) j.val) = (fun u : H ↦ e₁.symm (y u.val)) := rfl
    dsimp only; simp only [Equiv.symm_apply_apply]
    rw [hres] at hx; rw [hx]; simp

/-- Transport of `InformationTheory.IsPliableEncoding` along alphabet and broadcast equivalences. -/
theorem isPliableEncoding_comp_equiv {m : ℕ} {U : Finset (Finset (Fin m))} {α₁ α₂ β₁ β₂ : Type*}
    (e₁ : α₁ ≃ α₂) (e₂ : β₁ ≃ β₂) {enc : (Fin m → α₁) → β₁} :
    IsPliableEncoding U (fun y : Fin m → α₂ ↦ e₂ (enc (e₁.symm ∘ y))) ↔
      IsPliableEncoding U enc := by
  constructor
  · intro h H hH
    obtain ⟨i, dec, hi, hdec⟩ := h H hH
    refine ⟨i, fun p ↦ e₁.symm (dec (e₂ p.1, fun u ↦ e₁ (p.2 u))), hi, fun x ↦ ?_⟩
    have hx := hdec (e₁ ∘ x)
    have hcomp : e₁.symm ∘ (e₁ ∘ x) = x := by ext v; simp
    have hres : (fun j : H ↦ (e₁ ∘ x) j.val) = (fun u : H ↦ e₁ (x u.val)) := rfl
    dsimp only at hx; rw [hcomp, hres] at hx
    dsimp only; rw [hx]; simp
  · intro h H hH
    obtain ⟨i, dec, hi, hdec⟩ := h H hH
    refine ⟨i, fun p ↦ e₁ (dec (e₂.symm p.1, fun u ↦ e₁.symm (p.2 u))), hi, fun y ↦ ?_⟩
    have hx := hdec (e₁.symm ∘ y)
    have hres : (fun j : H ↦ (e₁.symm ∘ y) j.val) = (fun u : H ↦ e₁.symm (y u.val)) := rfl
    dsimp only; simp only [Equiv.symm_apply_apply]
    rw [hres] at hx; rw [hx]; simp

/-- Post-composing a VP encoding on a nonempty alphabet for a proper receiver set by an injective
map yields a VP encoding. -/
theorem isVPEncoding_comp_injective {m : ℕ} {U : Finset (Finset (Fin m))}
    (hU : IsProperReceiverSet U) {α β₁ β₂ : Type*} [Nonempty α]
    {f : β₁ → β₂} (hf : Injective f) {enc : (Fin m → α) → β₁} (h : IsVPEncoding U enc) :
    IsVPEncoding U (f ∘ enc) := by
  classical
  let a₀ : α := Classical.arbitrary α
  intro H hH
  obtain ⟨idx, dec, hidx, hdec⟩ := h H hH
  obtain ⟨i₀, hi₀⟩ := hU.exists_notMem hH
  refine ⟨fun p ↦ if hex : ∃ b : β₁, f b = p.1 then idx (Classical.choose hex, p.2) else i₀,
    fun p ↦ if hex : ∃ b : β₁, f b = p.1 then dec (Classical.choose hex, p.2) else a₀,
    fun b s ↦ ?_, fun x ↦ ?_⟩
  · dsimp only
    by_cases hex : ∃ b₀ : β₁, f b₀ = b
    · rw [dite_eq_left hex]
      exact hidx (Classical.choose hex) s
    · rw [dite_eq_right hex]
      exact hi₀
  · have hex : ∃ b : β₁, f b = (f ∘ enc) x := ⟨enc x, rfl⟩
    have hch : Classical.choose hex = enc x := hf (Classical.choose_spec hex)
    dsimp only
    rw [dite_eq_left hex, dite_eq_left hex, hch]
    exact hdec x

/-- Post-composing a pliable encoding on a nonempty alphabet by an injective map yields a pliable
encoding. -/
theorem isPliableEncoding_comp_injective {m : ℕ} {U : Finset (Finset (Fin m))}
    {α β₁ β₂ : Type*} [Nonempty α] {f : β₁ → β₂} (hf : Injective f)
    {enc : (Fin m → α) → β₁} (h : IsPliableEncoding U enc) :
    IsPliableEncoding U (f ∘ enc) := by
  classical
  let a₀ : α := Classical.arbitrary α
  intro H hH
  obtain ⟨i, dec, hi, hdec⟩ := h H hH
  refine ⟨i, fun p ↦ if hex : ∃ b : β₁, f b = p.1 then dec (Classical.choose hex, p.2) else a₀,
    hi, fun x ↦ ?_⟩
  have hex : ∃ b : β₁, f b = (f ∘ enc) x := ⟨enc x, rfl⟩
  have hch : Classical.choose hex = enc x := hf (Classical.choose_spec hex)
  dsimp only
  rw [dite_eq_left hex, hch]
  exact hdec x

/-- Antitonicity of `InformationTheory.IsVPEncoding` in the receiver set `U`: restricting to a
subset `U₁ ⊆ U₂` preserves VP encodings. -/
theorem isVPEncoding_mono {m : ℕ} {U₁ U₂ : Finset (Finset (Fin m))} (hU : U₁ ⊆ U₂)
    {α β : Type*} {enc : (Fin m → α) → β} (h : IsVPEncoding U₂ enc) :
    IsVPEncoding U₁ enc :=
  fun H hH ↦ h H (hU hH)

/-- Antitonicity of `InformationTheory.IsPliableEncoding` in the receiver set `U`: restricting to
a subset `U₁ ⊆ U₂` preserves pliable encodings. -/
theorem isPliableEncoding_mono {m : ℕ} {U₁ U₂ : Finset (Finset (Fin m))} (hU : U₁ ⊆ U₂)
    {α β : Type*} {enc : (Fin m → α) → β} (h : IsPliableEncoding U₂ enc) :
    IsPliableEncoding U₁ enc :=
  fun H hH ↦ h H (hU hH)

/-- Convert a pliable receiver set `U : Finset (Finset (Fin m))` together with a request
assignment `req : U → Fin m` into a `GenIndexCoding m U.card` instance via `U.equivFin`. -/
noncomputable def toGenIndexCoding {m : ℕ} (U : Finset (Finset (Fin m))) (req : U → Fin m) :
    GenIndexCoding m U.card where
  req := fun j ↦ req (U.equivFin.symm j)
  side := fun j ↦ (U.equivFin.symm j).val

/-- Definitional unfolding of `InformationTheory.toGenIndexCoding`. -/
lemma toGenIndexCoding_def {m : ℕ} (U : Finset (Finset (Fin m))) (req : U → Fin m) :
    toGenIndexCoding U req =
      { req := fun j ↦ req (U.equivFin.symm j)
        side := fun j ↦ (U.equivFin.symm j).val } := rfl

/-- Request evaluation for `InformationTheory.toGenIndexCoding`. -/
@[simp, grind =] theorem toGenIndexCoding_req {m : ℕ} (U : Finset (Finset (Fin m)))
    (req : U → Fin m) (j : Fin U.card) :
    (toGenIndexCoding U req).req j = req (U.equivFin.symm j) := rfl

/-- Side-information evaluation for `InformationTheory.toGenIndexCoding`. -/
@[simp, grind =] theorem toGenIndexCoding_side {m : ℕ} (U : Finset (Finset (Fin m)))
    (req : U → Fin m) (j : Fin U.card) :
    (toGenIndexCoding U req).side j = (U.equivFin.symm j).val := rfl

/-- `toGenIndexCoding U req` is loopless if and only if every receiver `h : U` requests a symbol
outside `h.1`. -/
theorem isLoopless_toGenIndexCoding_iff {m : ℕ} (U : Finset (Finset (Fin m)))
    (req : U → Fin m) :
    (toGenIndexCoding U req).IsLoopless ↔ ∀ h : U, req h ∉ h.val := by
  rw [GenIndexCoding.isLoopless_iff]
  constructor
  · intro h ⟨H, hH⟩
    simpa using h (U.equivFin ⟨H, hH⟩)
  · intro h j
    exact h (U.equivFin.symm j)

/-- A map `enc` is a pliable index encoding for `U` if and only if there exists a valid request
assignment `req : U → Fin m` (`req h ∉ h.1`) making `enc` a generalized index encoding for
`toGenIndexCoding U req`. -/
theorem isPliableEncoding_iff_exists_genIndexCoding {m : ℕ} {U : Finset (Finset (Fin m))}
    {α β : Type*} {enc : (Fin m → α) → β} :
    IsPliableEncoding U enc ↔
      ∃ req : U → Fin m, (∀ h, req h ∉ h.val) ∧ (toGenIndexCoding U req).IsIndexEncoding enc := by
  classical
  constructor
  · intro h
    have hch : ∀ h' : U, ∃ (i : Fin m) (dec : β × (h'.val → α) → α),
        i ∉ h'.val ∧ ∀ x : Fin m → α, dec (enc x, fun j : h'.val ↦ x j.val) = x i :=
      fun h' ↦ h h'.val h'.property
    let req : U → Fin m := fun h' ↦ Classical.choose (hch h')
    refine ⟨req, fun h' ↦ (Classical.choose_spec (hch h')).choose_spec.1, ?_⟩
    rw [GenIndexCoding.isIndexEncoding_iff]
    intro j
    let h' : U := U.equivFin.symm j
    let dec := (Classical.choose_spec (hch h')).choose
    refine ⟨fun p ↦ dec (p.1, fun u : h'.val ↦ p.2 ⟨u.val, by simp [h', u.property]⟩), fun x ↦ ?_⟩
    exact (Classical.choose_spec (hch h')).choose_spec.2 x
  · rintro ⟨req, hreq, henc⟩ H hH
    rw [GenIndexCoding.isIndexEncoding_iff] at henc
    let h' : U := ⟨H, hH⟩
    let j : Fin U.card := U.equivFin h'
    obtain ⟨dec, hdec⟩ := henc j
    have hj : U.equivFin.symm j = h' := U.equivFin.symm_apply_apply h'
    refine ⟨req h', fun p ↦ dec (p.1, fun u ↦ p.2 ⟨u.val, by
        have hu : u.val ∈ (U.equivFin.symm j).val := u.property
        simpa [hj, h'] using hu⟩), hreq h', fun x ↦ ?_⟩
    have hx := hdec x
    change dec (enc x, fun u ↦ x u.val) = x ((toGenIndexCoding U req).req j) at hx
    simpa [hj, h'] using hx

/-- Parallel (`l`-fold product) encoding of a pliable index encoding remains pliable for the same
receiver set `U`. -/
theorem IsPliableEncoding.pi {m : ℕ} {U : Finset (Finset (Fin m))} {α β : Type*}
    {enc : (Fin m → α) → β} (h : IsPliableEncoding U enc) (l : ℕ) :
    IsPliableEncoding U
      (fun x : Fin m → (Fin l → α) ↦ fun r : Fin l ↦ enc (fun i ↦ x i r)) := by
  intro H hH
  obtain ⟨i, dec, hi, hdec⟩ := h H hH
  refine ⟨i, fun p r ↦ dec (p.1 r, fun j : H ↦ p.2 j r), hi, fun x ↦ ?_⟩
  ext r
  exact hdec (fun i ↦ x i r)

end Encodings

/-! ### 2. Valid fibers and confusion characterization -/

section ValidFibers

/-- A subset `S ⊆ (Fin m → α)` is a **VP-valid fiber** for `U` if for every receiver `H ∈ U` and
every side-information realization `s : H → α`, there is a single coordinate `i ∉ H` on which all
messages in `S` consistent with `s` agree. -/
def IsVPValidFiber {m : ℕ} (U : Finset (Finset (Fin m))) {α : Type*}
    (S : Set (Fin m → α)) : Prop :=
  ∀ H ∈ U, ∀ s : H → α, ∃ i ∉ H,
    ∀ x ∈ S, ∀ y ∈ S, (fun j : H ↦ x j.val) = s → (fun j : H ↦ y j.val) = s → x i = y i

/-- Definitional unfolding of `InformationTheory.IsVPValidFiber`. -/
lemma isVPValidFiber_def {m : ℕ} (U : Finset (Finset (Fin m))) {α : Type*}
    (S : Set (Fin m → α)) :
    IsVPValidFiber U S =
      ∀ H ∈ U, ∀ s : H → α, ∃ i ∉ H,
        ∀ x ∈ S, ∀ y ∈ S, (fun j : H ↦ x j.val) = s → (fun j : H ↦ y j.val) = s → x i = y i := rfl

/-- Logical characterization of `InformationTheory.IsVPValidFiber`. -/
@[grind =] theorem isVPValidFiber_iff {m : ℕ} {U : Finset (Finset (Fin m))} {α : Type*}
    {S : Set (Fin m → α)} :
    IsVPValidFiber U S ↔
      ∀ H ∈ U, ∀ s : H → α, ∃ i ∉ H,
        ∀ x ∈ S, ∀ y ∈ S, (fun j : H ↦ x j.val) = s → (fun j : H ↦ y j.val) = s → x i = y i := .rfl

/-- Subsets of a VP-valid fiber remain VP-valid. -/
theorem IsVPValidFiber.anti {m : ℕ} {U : Finset (Finset (Fin m))} {α : Type*}
    {S₁ S₂ : Set (Fin m → α)} (hS : S₁ ⊆ S₂) (h : IsVPValidFiber U S₂) :
    IsVPValidFiber U S₁ := by
  intro H hH s
  obtain ⟨i, hi, heq⟩ := h H hH s
  exact ⟨i, hi, fun x hx y hy hsx hsy ↦ heq x (hS hx) y (hS hy) hsx hsy⟩

/-- **Fiber characterization of VP encodings**: on a nonempty alphabet and proper receiver set,
`enc` is a VP encoding if and only if every preimage fiber `enc ⁻¹' {c}` is VP-valid. -/
theorem isVPEncoding_iff_forall_isVPValidFiber {m : ℕ} {U : Finset (Finset (Fin m))}
    {α β : Type*} [Nonempty α] (hU : IsProperReceiverSet U) {enc : (Fin m → α) → β} :
    IsVPEncoding U enc ↔ ∀ c : β, IsVPValidFiber U (enc ⁻¹' {c}) := by
  classical
  constructor
  · intro h c H hH s
    obtain ⟨idx, dec, hidx, hdec⟩ := h H hH
    refine ⟨idx (c, s), hidx c s, fun x hx y hy hsx hsy ↦ ?_⟩
    have hdx := hdec x
    have hdy := hdec y
    rw [show enc x = c from hx, hsx] at hdx
    rw [show enc y = c from hy, hsy] at hdy
    rw [← hdx, ← hdy]
  · intro h H hH
    let a₀ : α := Classical.arbitrary α
    have hnot : ∀ b : β, ∀ s : H → α, ∃ i : Fin m, i ∉ H := fun _ _ ↦ hU.exists_notMem hH
    let idx : β × (H → α) → Fin m := fun p ↦
      if hex : ∃ x : Fin m → α, enc x = p.1 ∧ (fun j : H ↦ x j.val) = p.2
      then Classical.choose (h p.1 H hH p.2)
      else Classical.choose (hnot p.1 p.2)
    let dec : β × (H → α) → α := fun p ↦
      if hex : ∃ x : Fin m → α, enc x = p.1 ∧ (fun j : H ↦ x j.val) = p.2
      then (Classical.choose hex) (idx p)
      else a₀
    refine ⟨idx, dec, fun b s ↦ ?_, fun x ↦ ?_⟩
    · dsimp only [idx]
      by_cases hex : ∃ x : Fin m → α, enc x = b ∧ (fun j : H ↦ x j.val) = s
      · rw [dite_eq_left hex]
        exact (Classical.choose_spec (h b H hH s)).1
      · rw [dite_eq_right hex]
        exact Classical.choose_spec (hnot b s)
    · have hex : ∃ y : Fin m → α, enc y = enc x ∧
          (fun j : H ↦ y j.val) = (fun j : H ↦ x j.val) := ⟨x, rfl, rfl⟩
      dsimp only [dec, idx]
      rw [dite_eq_left hex, dite_eq_left hex]
      obtain ⟨hyenc, hys⟩ := Classical.choose_spec hex
      exact (Classical.choose_spec (h (enc x) H hH (fun j : H ↦ x j.val))).2
        (Classical.choose hex) hyenc x rfl hys rfl

/-- **Confusion characterization of pliable encodings** on nonempty alphabets. -/
theorem isPliableEncoding_iff_forall_eq_of_eq_sideInfo {m : ℕ} {U : Finset (Finset (Fin m))}
    {α β : Type*} [Nonempty α] {enc : (Fin m → α) → β} :
    IsPliableEncoding U enc ↔
      ∀ H ∈ U, ∃ i ∉ H, ∀ x y : Fin m → α,
        enc x = enc y → (∀ j ∈ H, x j = y j) → x i = y i := by
  classical
  constructor
  · intro h H hH
    obtain ⟨i, dec, hi, hdec⟩ := h H hH
    refine ⟨i, hi, fun x y henc hside ↦ ?_⟩
    have hres : (fun j : H ↦ x j.val) = (fun j : H ↦ y j.val) := by
        ext j; exact hside j.val j.property
    rw [← hdec x, ← hdec y, henc, hres]
  · intro h H hH
    obtain ⟨i, hi, heq⟩ := h H hH
    let a₀ : α := Classical.arbitrary α
    refine ⟨i, fun p ↦
        if hex : ∃ x : Fin m → α, enc x = p.1 ∧ (fun j : H ↦ x j.val) = p.2
        then (Classical.choose hex) i
        else a₀,
      hi, fun x ↦ ?_⟩
    have hex : ∃ y : Fin m → α, enc y = enc x ∧
        (fun j : H ↦ y j.val) = (fun j : H ↦ x j.val) := ⟨x, rfl, rfl⟩
    dsimp only
    rw [dite_eq_left hex]
    obtain ⟨hyenc, hyres⟩ := Classical.choose_spec hex
    exact heq (Classical.choose hex) x hyenc fun j hj ↦ congrFun hyres ⟨j, hj⟩

/-- **Fiber counting bound**: if `S : Finset (Fin m → α)` is a VP-valid fiber for `U` and
`H ∈ U` is proper (`H ≠ Finset.univ`), then `S.card ≤ (Fintype.card α) ^ (m - 1)`. -/
theorem card_le_pow_sub_one_of_isVPValidFiber {m : ℕ} {U : Finset (Finset (Fin m))}
    {α : Type*} [Fintype α] {H : Finset (Fin m)} (hH : H ∈ U) (hHne : H ≠ Finset.univ)
    {S : Finset (Fin m → α)} (hS : IsVPValidFiber U (S : Set (Fin m → α))) :
    S.card ≤ (Fintype.card α) ^ (m - 1) := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_notMem_of_ne_univ hHne
  have hcard_le : H.card + 1 ≤ m := by
    have hle := Finset.card_le_card (Finset.subset_univ (insert i₀ H))
    rwa [Finset.card_insert_of_notMem hi₀, Finset.card_univ, Fintype.card_fin] at hle
  have hfiber_card : ∀ s : H → α,
      (S.filter fun x ↦ (fun j : H ↦ x j.val) = s).card ≤
        (Fintype.card α) ^ (m - 1 - H.card) := by
    intro s
    set Sf := S.filter fun x ↦ (fun j : H ↦ x j.val) = s
    rcases Sf.eq_empty_or_nonempty with h_empty | ⟨x₀, hx₀⟩
    · rw [h_empty, Finset.card_empty]; exact Nat.zero_le _
    · obtain ⟨i, hi, heq⟩ := hS H hH s
      let H' := insert i H
      have hx₀_mem : x₀ ∈ S := (Finset.mem_filter.mp hx₀).1
      have hx₀_s : (fun j : H ↦ x₀ j.val) = s := (Finset.mem_filter.mp hx₀).2
      let proj : Sf → (↥(H'ᶜ) → α) := fun x j ↦ x.val j.val
      have hproj : Injective proj := by
        intro x y hxy; apply Subtype.ext; ext k
        by_cases hkH : k ∈ H
        · exact (congrFun (Finset.mem_filter.mp x.property).2 ⟨k, hkH⟩).trans
            (congrFun (Finset.mem_filter.mp y.property).2 ⟨k, hkH⟩).symm
        · by_cases hki : k = i
          · subst hki
            exact (heq x.val (Finset.mem_filter.mp x.property).1 x₀ hx₀_mem
              (Finset.mem_filter.mp x.property).2 hx₀_s).trans
              (heq y.val (Finset.mem_filter.mp y.property).1 x₀ hx₀_mem
                (Finset.mem_filter.mp y.property).2 hx₀_s).symm
          · exact congrFun hxy ⟨k, Finset.mem_compl.mpr fun hkH' ↦
              (Finset.mem_insert.mp hkH').elim hki hkH⟩
      have hle := Fintype.card_le_of_injective proj hproj
      rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, Finset.card_compl,
        Fintype.card_fin, Finset.card_insert_of_notMem hi] at hle
      rwa [show m - (H.card + 1) = m - 1 - H.card by omega] at hle
  have hpart : S.card = ∑ s : H → α, (S.filter fun x ↦ (fun j : H ↦ x j.val) = s).card := by
    simpa using Finset.card_eq_sum_card_fiberwise (f := fun x (j : H) ↦ x j.val) (s := S)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  calc S.card
      = ∑ s : H → α, (S.filter fun x ↦ (fun j : H ↦ x j.val) = s).card := hpart
    _ ≤ ∑ _ : H → α, (Fintype.card α) ^ (m - 1 - H.card) :=
      Finset.sum_le_sum fun s _ ↦ hfiber_card s
    _ = (Fintype.card α) ^ H.card * (Fintype.card α) ^ (m - 1 - H.card) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_coe]
    _ = (Fintype.card α) ^ (H.card + (m - 1 - H.card)) := (pow_add _ _ _).symm
    _ = (Fintype.card α) ^ (m - 1) := by congr 1; omega

end ValidFibers

/-! ### 3. Minimum broadcast size and rates -/

section MinSizeAndRates

/-- The minimum broadcast alphabet size `vpMinSize U k` for a VP index encoding of `U` over message
alphabet `Fin k`. -/
noncomputable def vpMinSize {m : ℕ} (U : Finset (Finset (Fin m))) (k : ℕ) : ℕ :=
  sInf {t : ℕ | 0 < t ∧ ∃ enc : (Fin m → Fin k) → Fin t, IsVPEncoding U enc}

/-- Definitional unfolding of `InformationTheory.vpMinSize`. -/
lemma vpMinSize_def {m : ℕ} (U : Finset (Finset (Fin m))) (k : ℕ) :
    vpMinSize U k =
      sInf {t : ℕ | 0 < t ∧ ∃ enc : (Fin m → Fin k) → Fin t, IsVPEncoding U enc} := rfl

/-- The minimum broadcast alphabet size `pliableMinSize U k` for a pliable index encoding of `U`
over message alphabet `Fin k`. -/
noncomputable def pliableMinSize {m : ℕ} (U : Finset (Finset (Fin m))) (k : ℕ) : ℕ :=
  sInf {t : ℕ | 0 < t ∧ ∃ enc : (Fin m → Fin k) → Fin t, IsPliableEncoding U enc}

/-- Definitional unfolding of `InformationTheory.pliableMinSize`. -/
lemma pliableMinSize_def {m : ℕ} (U : Finset (Finset (Fin m))) (k : ℕ) :
    pliableMinSize U k =
      sInf {t : ℕ | 0 < t ∧ ∃ enc : (Fin m → Fin k) → Fin t, IsPliableEncoding U enc} := rfl

private lemma exists_fin_pliableEncoding_trivial {m k : ℕ} {U : Finset (Finset (Fin m))}
    (hk : 1 ≤ k) (hU : IsProperReceiverSet U) :
    0 < k ^ m ∧ ∃ enc : (Fin m → Fin k) → Fin (k ^ m), IsPliableEncoding U enc := by
  let e : (Fin m → Fin k) ≃ Fin (k ^ m) := Fintype.equivFinOfCardEq (by simp)
  exact ⟨Nat.pow_pos hk, e,
    (isPliableEncoding_comp_equiv (Equiv.refl (Fin k)) e).mpr (isPliableEncoding_id hU (Fin k))⟩

private lemma exists_fin_vpEncoding_trivial {m k : ℕ} {U : Finset (Finset (Fin m))}
    (hk : 1 ≤ k) (hU : IsProperReceiverSet U) :
    0 < k ^ m ∧ ∃ enc : (Fin m → Fin k) → Fin (k ^ m), IsVPEncoding U enc :=
  let ⟨hpos, enc, henc⟩ := exists_fin_pliableEncoding_trivial hk hU
  ⟨hpos, enc, henc.isVPEncoding⟩

/-- Characterization of `vpMinSize U k ≤ t` via existence of a VP encoding into any finite
alphabet `β` of cardinality `t`. -/
theorem vpMinSize_le_iff_exists_encoding {m k t : ℕ} {U : Finset (Finset (Fin m))}
    (hk : 1 ≤ k) (hU : IsProperReceiverSet U) {β : Type*} [Fintype β]
    (hcard : Fintype.card β = t) :
    vpMinSize U k ≤ t ↔ ∃ enc : (Fin m → Fin k) → β, IsVPEncoding U enc := by
  have hne_k : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let e : β ≃ Fin t := Fintype.equivFinOfCardEq hcard
  constructor
  · intro hle
    have hmem := Nat.sInf_mem
      (⟨k ^ m, exists_fin_vpEncoding_trivial hk hU⟩ :
        {r : ℕ | 0 < r ∧ ∃ enc : (Fin m → Fin k) → Fin r, IsVPEncoding U enc}.Nonempty)
    rw [← vpMinSize_def] at hmem
    obtain ⟨_, enc₀, henc₀⟩ := hmem
    have h1 := isVPEncoding_comp_injective hU (Fin.castLE_injective hle) henc₀
    exact ⟨_, (isVPEncoding_comp_equiv (Equiv.refl (Fin k)) e.symm).mpr h1⟩
  · rintro ⟨enc, henc⟩
    have hpos : 0 < t := hcard ▸ Fintype.card_pos_iff.mpr ⟨enc (fun _ ↦ ⟨0, hk⟩)⟩
    exact Nat.sInf_le ⟨hpos, e ∘ enc, (isVPEncoding_comp_equiv (Equiv.refl (Fin k)) e).mpr henc⟩

/-- Characterization of `pliableMinSize U k ≤ t` via existence of a pliable encoding into any
finite alphabet `β` of cardinality `t`. -/
theorem pliableMinSize_le_iff_exists_encoding {m k t : ℕ} {U : Finset (Finset (Fin m))}
    (hk : 1 ≤ k) (hU : IsProperReceiverSet U) {β : Type*} [Fintype β]
    (hcard : Fintype.card β = t) :
    pliableMinSize U k ≤ t ↔ ∃ enc : (Fin m → Fin k) → β, IsPliableEncoding U enc := by
  have hne_k : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let e : β ≃ Fin t := Fintype.equivFinOfCardEq hcard
  constructor
  · intro hle
    have hmem := Nat.sInf_mem
      (⟨k ^ m, exists_fin_pliableEncoding_trivial hk hU⟩ :
        {r : ℕ | 0 < r ∧ ∃ enc : (Fin m → Fin k) → Fin r, IsPliableEncoding U enc}.Nonempty)
    rw [← pliableMinSize_def] at hmem
    obtain ⟨_, enc₀, henc₀⟩ := hmem
    have h1 := isPliableEncoding_comp_injective (Fin.castLE_injective hle) henc₀
    exact ⟨_, (isPliableEncoding_comp_equiv (Equiv.refl (Fin k)) e.symm).mpr h1⟩
  · rintro ⟨enc, henc⟩
    have hpos : 0 < t := hcard ▸ Fintype.card_pos_iff.mpr ⟨enc (fun _ ↦ ⟨0, hk⟩)⟩
    exact Nat.sInf_le
      ⟨hpos, e ∘ enc, (isPliableEncoding_comp_equiv (Equiv.refl (Fin k)) e).mpr henc⟩

/-- Every proper receiver set admits a VP encoding achieving `vpMinSize U k`. -/
theorem exists_isVPEncoding_vpMinSize {m k : ℕ} {U : Finset (Finset (Fin m))}
    (hk : 1 ≤ k) (hU : IsProperReceiverSet U) :
    ∃ enc : (Fin m → Fin k) → Fin (vpMinSize U k), IsVPEncoding U enc :=
  (vpMinSize_le_iff_exists_encoding hk hU (Fintype.card_fin _)).mp le_rfl

/-- Every proper receiver set admits a pliable encoding achieving `pliableMinSize U k`. -/
theorem exists_isPliableEncoding_pliableMinSize {m k : ℕ} {U : Finset (Finset (Fin m))}
    (hk : 1 ≤ k) (hU : IsProperReceiverSet U) :
    ∃ enc : (Fin m → Fin k) → Fin (pliableMinSize U k), IsPliableEncoding U enc :=
  (pliableMinSize_le_iff_exists_encoding hk hU (Fintype.card_fin _)).mp le_rfl

/-- Positivity `1 ≤ vpMinSize U k` for `1 ≤ k` and a proper receiver set `U`. -/
theorem one_le_vpMinSize {m k : ℕ} {U : Finset (Finset (Fin m))}
    (hk : 1 ≤ k) (hU : IsProperReceiverSet U) : 1 ≤ vpMinSize U k := by
  obtain ⟨enc, -⟩ := exists_isVPEncoding_vpMinSize hk hU
  exact (enc (fun _ ↦ ⟨0, hk⟩)).pos

/-- Trivial upper bound `vpMinSize U k ≤ k ^ m`. -/
theorem vpMinSize_le_pow {m k : ℕ} {U : Finset (Finset (Fin m))}
    (hk : 1 ≤ k) (hU : IsProperReceiverSet U) : vpMinSize U k ≤ k ^ m :=
  Nat.sInf_le (exists_fin_vpEncoding_trivial hk hU)

/-- Positivity `1 ≤ pliableMinSize U k` for `1 ≤ k` and a proper receiver set `U`. -/
theorem one_le_pliableMinSize {m k : ℕ} {U : Finset (Finset (Fin m))}
    (hk : 1 ≤ k) (hU : IsProperReceiverSet U) : 1 ≤ pliableMinSize U k := by
  obtain ⟨enc, -⟩ := exists_isPliableEncoding_pliableMinSize hk hU
  exact (enc (fun _ ↦ ⟨0, hk⟩)).pos

/-- Trivial upper bound `pliableMinSize U k ≤ k ^ m`. -/
theorem pliableMinSize_le_pow {m k : ℕ} {U : Finset (Finset (Fin m))}
    (hk : 1 ≤ k) (hU : IsProperReceiverSet U) : pliableMinSize U k ≤ k ^ m :=
  Nat.sInf_le (exists_fin_pliableEncoding_trivial hk hU)

/-- Every pliable encoding is a VP encoding, hence `vpMinSize U k ≤ pliableMinSize U k`. -/
theorem vpMinSize_le_pliableMinSize {m k : ℕ} {U : Finset (Finset (Fin m))}
    (hk : 1 ≤ k) (hU : IsProperReceiverSet U) : vpMinSize U k ≤ pliableMinSize U k := by
  obtain ⟨enc, henc⟩ := exists_isPliableEncoding_pliableMinSize hk hU
  exact (vpMinSize_le_iff_exists_encoding hk hU (Fintype.card_fin _)).mpr
    ⟨enc, henc.isVPEncoding⟩

/-- The very-pliable (VP) rate `α_k(U) = log (vpMinSize U k) / log k` for alphabet size `k`. -/
noncomputable def vpRate {m : ℕ} (U : Finset (Finset (Fin m))) (k : ℕ) : ℝ :=
  Real.log (vpMinSize U k : ℝ) / Real.log (k : ℝ)

/-- Definitional unfolding of `InformationTheory.vpRate`. -/
lemma vpRate_def {m : ℕ} (U : Finset (Finset (Fin m))) (k : ℕ) :
    vpRate U k = Real.log (vpMinSize U k : ℝ) / Real.log (k : ℝ) := rfl

/-- The pliable index coding rate `β_k(U) = log (pliableMinSize U k) / log k` for alphabet
size `k`. -/
noncomputable def pliableRate {m : ℕ} (U : Finset (Finset (Fin m))) (k : ℕ) : ℝ :=
  Real.log (pliableMinSize U k : ℝ) / Real.log (k : ℝ)

/-- Definitional unfolding of `InformationTheory.pliableRate`. -/
lemma pliableRate_def {m : ℕ} (U : Finset (Finset (Fin m))) (k : ℕ) :
    pliableRate U k = Real.log (pliableMinSize U k : ℝ) / Real.log (k : ℝ) := rfl

/-- The optimal VP rate `α_*(U) = inf_{k ≥ 2} α_k(U)`. -/
noncomputable def vpOptRate {m : ℕ} (U : Finset (Finset (Fin m))) : ℝ :=
  sInf ((fun k : ℕ ↦ vpRate U k) '' {k : ℕ | 2 ≤ k})

/-- Definitional unfolding of `InformationTheory.vpOptRate`. -/
lemma vpOptRate_def {m : ℕ} (U : Finset (Finset (Fin m))) :
    vpOptRate U = sInf ((fun k : ℕ ↦ vpRate U k) '' {k : ℕ | 2 ≤ k}) := rfl

/-- The optimal pliable rate `β_*(U) = inf_{k ≥ 2} β_k(U)`. -/
noncomputable def pliableOptRate {m : ℕ} (U : Finset (Finset (Fin m))) : ℝ :=
  sInf ((fun k : ℕ ↦ pliableRate U k) '' {k : ℕ | 2 ≤ k})

/-- Definitional unfolding of `InformationTheory.pliableOptRate`. -/
lemma pliableOptRate_def {m : ℕ} (U : Finset (Finset (Fin m))) :
    pliableOptRate U = sInf ((fun k : ℕ ↦ pliableRate U k) '' {k : ℕ | 2 ≤ k}) := rfl

/-- The asymptotic VP rate `α_∞(U) = liminf_{k → ∞} α_k(U)`. -/
noncomputable def vpAsympRate {m : ℕ} (U : Finset (Finset (Fin m))) : ℝ :=
  Filter.liminf (fun k : ℕ ↦ vpRate U k) Filter.atTop

/-- Definitional unfolding of `InformationTheory.vpAsympRate`. -/
lemma vpAsympRate_def {m : ℕ} (U : Finset (Finset (Fin m))) :
    vpAsympRate U = Filter.liminf (fun k : ℕ ↦ vpRate U k) Filter.atTop := rfl

/-- The asymptotic pliable rate `β_∞(U) = liminf_{k → ∞} β_k(U)`. -/
noncomputable def pliableAsympRate {m : ℕ} (U : Finset (Finset (Fin m))) : ℝ :=
  Filter.liminf (fun k : ℕ ↦ pliableRate U k) Filter.atTop

/-- Definitional unfolding of `InformationTheory.pliableAsympRate`. -/
lemma pliableAsympRate_def {m : ℕ} (U : Finset (Finset (Fin m))) :
    pliableAsympRate U = Filter.liminf (fun k : ℕ ↦ pliableRate U k) Filter.atTop := rfl

private lemma log_natCast_pos {k : ℕ} (hk : 2 ≤ k) : 0 < Real.log (k : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < k))

private lemma rate_le_card_of_le_pow {m k t : ℕ} (hk : 2 ≤ k) (ht₁ : 1 ≤ t) (ht₂ : t ≤ k ^ m) :
    Real.log (t : ℝ) / Real.log (k : ℝ) ≤ (m : ℝ) := by
  rw [div_le_iff₀ (log_natCast_pos hk)]
  calc Real.log (t : ℝ)
      ≤ Real.log ((k : ℝ) ^ m) :=
        Real.log_le_log (by exact_mod_cast ht₁) (by exact_mod_cast ht₂)
    _ = (m : ℝ) * Real.log (k : ℝ) := Real.log_pow (k : ℝ) m

/-- Nonnegativity `0 ≤ vpRate U k` for `2 ≤ k` and a proper receiver set `U`. -/
theorem vpRate_nonneg {m k : ℕ} {U : Finset (Finset (Fin m))}
    (hk : 2 ≤ k) (hU : IsProperReceiverSet U) : 0 ≤ vpRate U k :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast one_le_vpMinSize (by omega) hU))
    (log_natCast_pos hk).le

/-- Trivial upper bound `vpRate U k ≤ m` for `2 ≤ k` and a proper receiver set `U`. -/
theorem vpRate_le_card {m k : ℕ} {U : Finset (Finset (Fin m))}
    (hk : 2 ≤ k) (hU : IsProperReceiverSet U) : vpRate U k ≤ (m : ℝ) :=
  rate_le_card_of_le_pow hk (one_le_vpMinSize (by omega) hU) (vpMinSize_le_pow (by omega) hU)

/-- Nonnegativity `0 ≤ pliableRate U k` for `2 ≤ k` and a proper receiver set `U`. -/
theorem pliableRate_nonneg {m k : ℕ} {U : Finset (Finset (Fin m))}
    (hk : 2 ≤ k) (hU : IsProperReceiverSet U) : 0 ≤ pliableRate U k :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast one_le_pliableMinSize (by omega) hU))
    (log_natCast_pos hk).le

/-- Trivial upper bound `pliableRate U k ≤ m` for `2 ≤ k` and a proper receiver set `U`. -/
theorem pliableRate_le_card {m k : ℕ} {U : Finset (Finset (Fin m))}
    (hk : 2 ≤ k) (hU : IsProperReceiverSet U) : pliableRate U k ≤ (m : ℝ) :=
  rate_le_card_of_le_pow hk (one_le_pliableMinSize (by omega) hU)
    (pliableMinSize_le_pow (by omega) hU)

/-- Every pliable rate bounds the VP rate at the same alphabet size: `vpRate U k ≤ pliableRate U k`.
-/
theorem vpRate_le_pliableRate {m k : ℕ} {U : Finset (Finset (Fin m))}
    (hk : 2 ≤ k) (hU : IsProperReceiverSet U) : vpRate U k ≤ pliableRate U k :=
  div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast one_le_vpMinSize (by omega) hU)
      (by exact_mod_cast vpMinSize_le_pliableMinSize (by omega) hU))
    (log_natCast_pos hk).le

private lemma bddBelow_vpRate_image {m : ℕ} {U : Finset (Finset (Fin m))}
    (hU : IsProperReceiverSet U) :
    BddBelow ((fun k : ℕ ↦ vpRate U k) '' {k : ℕ | 2 ≤ k}) :=
  ⟨0, by rintro _ ⟨k, hk, rfl⟩; exact vpRate_nonneg hk hU⟩

private lemma bddBelow_pliableRate_image {m : ℕ} {U : Finset (Finset (Fin m))}
    (hU : IsProperReceiverSet U) :
    BddBelow ((fun k : ℕ ↦ pliableRate U k) '' {k : ℕ | 2 ≤ k}) :=
  ⟨0, by rintro _ ⟨k, hk, rfl⟩; exact pliableRate_nonneg hk hU⟩

/-- Infimal rate comparison `α_*(U) ≤ β_*(U)`. -/
theorem vpOptRate_le_pliableOptRate {m : ℕ} {U : Finset (Finset (Fin m))}
    (hU : IsProperReceiverSet U) : vpOptRate U ≤ pliableOptRate U := by
  rw [vpOptRate_def, pliableOptRate_def]
  refine le_csInf ⟨pliableRate U 2, 2, by simp, rfl⟩ ?_
  rintro _ ⟨k, hk, rfl⟩
  exact (csInf_le (bddBelow_vpRate_image hU) ⟨k, hk, rfl⟩).trans (vpRate_le_pliableRate hk hU)

/-- Asymptotic rate comparison `α_∞(U) ≤ β_∞(U)`. -/
theorem vpAsympRate_le_pliableAsympRate {m : ℕ} {U : Finset (Finset (Fin m))}
    (hU : IsProperReceiverSet U) : vpAsympRate U ≤ pliableAsympRate U := by
  rw [vpAsympRate_def, pliableAsympRate_def]
  refine Filter.liminf_le_liminf ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk
    exact vpRate_le_pliableRate hk hU
  · exact ⟨0, (eventually_ge_atTop 2).mono fun k hk ↦ vpRate_nonneg hk hU⟩
  · exact isCoboundedUnder_ge_of_eventually_le atTop
      (f := fun k ↦ pliableRate U k)
      ((eventually_ge_atTop 2).mono fun k hk ↦ pliableRate_le_card hk hU)

/-- Infimal VP rate never exceeds asymptotic VP rate: `α_*(U) ≤ α_∞(U)`. -/
theorem vpOptRate_le_vpAsympRate {m : ℕ} {U : Finset (Finset (Fin m))}
    (hU : IsProperReceiverSet U) : vpOptRate U ≤ vpAsympRate U := by
  rw [vpAsympRate_def]
  refine le_liminf_of_le ?_ ?_
  · exact isCoboundedUnder_ge_of_eventually_le atTop
      (f := fun k ↦ vpRate U k)
      ((eventually_ge_atTop 2).mono fun k hk ↦ vpRate_le_card hk hU)
  · filter_upwards [eventually_ge_atTop 2] with k hk
    rw [vpOptRate_def]
    exact csInf_le (bddBelow_vpRate_image hU) ⟨k, hk, rfl⟩

/-- Infimal pliable rate never exceeds asymptotic pliable rate: `β_*(U) ≤ β_∞(U)`. -/
theorem pliableOptRate_le_pliableAsympRate {m : ℕ} {U : Finset (Finset (Fin m))}
    (hU : IsProperReceiverSet U) : pliableOptRate U ≤ pliableAsympRate U := by
  rw [pliableAsympRate_def]
  refine le_liminf_of_le ?_ ?_
  · exact isCoboundedUnder_ge_of_eventually_le atTop
      (f := fun k ↦ pliableRate U k)
      ((eventually_ge_atTop 2).mono fun k hk ↦ pliableRate_le_card hk hU)
  · filter_upwards [eventually_ge_atTop 2] with k hk
    rw [pliableOptRate_def]
    exact csInf_le (bddBelow_pliableRate_image hU) ⟨k, hk, rfl⟩

end MinSizeAndRates

/-! ### 4. Main general theorems and singleton-receiver characterizations -/

section GeneralTheorems

/-- **Universal VP lower bound (size form)**: for any nonempty proper receiver set `U` and `1 ≤ k`,
every VP encoding uses at least `k` codewords (`k ≤ vpMinSize U k`). -/
theorem le_vpMinSize_of_nonempty {m k : ℕ} {U : Finset (Finset (Fin m))}
    (hUne : U.Nonempty) (hU : IsProperReceiverSet U) (hk : 1 ≤ k) :
    k ≤ vpMinSize U k := by
  classical
  obtain ⟨H, hH⟩ := hUne
  have hHne : H ≠ Finset.univ := hU H hH
  obtain ⟨i₀, -⟩ := hU.exists_notMem hH
  obtain ⟨enc, henc⟩ := exists_isVPEncoding_vpMinSize hk hU
  have hne_k : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hfib := (isVPEncoding_iff_forall_isVPValidFiber hU).mp henc
  have hcard_fib : ∀ c : Fin (vpMinSize U k),
      (Finset.univ.filter fun x : Fin m → Fin k ↦ enc x = c).card ≤ k ^ (m - 1) := by
    intro c
    let S : Finset (Fin m → Fin k) := Finset.univ.filter fun x ↦ enc x = c
    have hSc : (S : Set (Fin m → Fin k)) = enc ⁻¹' {c} := by ext x; simp [S]
    have hSval : IsVPValidFiber U (S : Set (Fin m → Fin k)) := hSc ▸ hfib c
    simpa [S] using card_le_pow_sub_one_of_isVPValidFiber hH hHne hSval
  have hsum : (Finset.univ : Finset (Fin m → Fin k)).card =
      ∑ c : Fin (vpMinSize U k),
        (Finset.univ.filter fun x : Fin m → Fin k ↦ enc x = c).card := by
    simpa using Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
      (f := enc) (fun _ _ ↦ Finset.mem_univ _)
  have hmul : k ^ m ≤ vpMinSize U k * k ^ (m - 1) := by
    calc k ^ m
        = (Finset.univ : Finset (Fin m → Fin k)).card := by simp
      _ = ∑ c : Fin (vpMinSize U k),
            (Finset.univ.filter fun x : Fin m → Fin k ↦ enc x = c).card := hsum
      _ ≤ ∑ _ : Fin (vpMinSize U k), k ^ (m - 1) :=
        Finset.sum_le_sum fun c _ ↦ hcard_fib c
      _ = vpMinSize U k * k ^ (m - 1) := by simp
  have hkm : k ^ m = k * k ^ (m - 1) := by
    have hm_pos : 1 ≤ m := Nat.succ_le_of_lt i₀.pos
    conv_lhs => rw [show m = 1 + (m - 1) by omega, pow_add, pow_one]
  exact Nat.le_of_mul_le_mul_right (hkm ▸ hmul) (Nat.pow_pos hk)

/-- **Universal VP lower bound (rate form)**: for any nonempty proper receiver set `U` and
`2 ≤ k`, `1 ≤ vpRate U k`. -/
theorem one_le_vpRate {m k : ℕ} {U : Finset (Finset (Fin m))}
    (hUne : U.Nonempty) (hU : IsProperReceiverSet U) (hk : 2 ≤ k) :
    1 ≤ vpRate U k := by
  rw [vpRate_def, one_le_div (log_natCast_pos hk)]
  exact Real.log_le_log (by exact_mod_cast (by omega : 0 < k))
    (by exact_mod_cast le_vpMinSize_of_nonempty hUne hU (by omega))

/-- Monotonicity of `pliableMinSize` in the alphabet size `k` (`1 ≤ k₁ ≤ k₂`). -/
theorem pliableMinSize_mono {m k₁ k₂ : ℕ} {U : Finset (Finset (Fin m))}
    (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) (hU : IsProperReceiverSet U) :
    pliableMinSize U k₁ ≤ pliableMinSize U k₂ := by
  obtain ⟨enc₂, henc₂⟩ := exists_isPliableEncoding_pliableMinSize (hk₁.trans hk) hU
  let ι : Fin k₁ → Fin k₂ := Fin.castLE hk
  let π : Fin k₂ → Fin k₁ := fun b ↦ if hb : b.val < k₁ then ⟨b.val, hb⟩ else ⟨0, hk₁⟩
  have henc₁ : IsPliableEncoding U (fun x : Fin m → Fin k₁ ↦ enc₂ (ι ∘ x)) := by
    intro H hH
    obtain ⟨i, dec₂, hi, hdec₂⟩ := henc₂ H hH
    refine ⟨i, fun p ↦ π (dec₂ (p.1, fun j ↦ ι (p.2 j))), hi, fun x ↦ ?_⟩
    have hx := hdec₂ (ι ∘ x)
    have hres : (fun j : H ↦ (ι ∘ x) j.val) = (fun j : H ↦ ι (x j.val)) := rfl
    dsimp only at hx ⊢
    rw [hres] at hx
    rw [hx]
    simp [π, ι, (x i).isLt]
  exact (pliableMinSize_le_iff_exists_encoding hk₁ hU (Fintype.card_fin _)).mpr ⟨_, henc₁⟩

/-- Submultiplicativity of `pliableMinSize` at alphabet powers:
`pliableMinSize U (k ^ l) ≤ (pliableMinSize U k) ^ l`. -/
theorem pliableMinSize_pow_le {m k : ℕ} {U : Finset (Finset (Fin m))}
    (hk : 1 ≤ k) (hU : IsProperReceiverSet U) (l : ℕ) :
    pliableMinSize U (k ^ l) ≤ (pliableMinSize U k) ^ l := by
  obtain ⟨enc, henc⟩ := exists_isPliableEncoding_pliableMinSize hk hU
  let e₁ : (Fin l → Fin k) ≃ Fin (k ^ l) := Fintype.equivFinOfCardEq (by simp)
  let e₂ : (Fin l → Fin (pliableMinSize U k)) ≃ Fin ((pliableMinSize U k) ^ l) :=
    Fintype.equivFinOfCardEq (by simp)
  have hcomp : IsPliableEncoding U
      (fun y : Fin m → Fin (k ^ l) ↦ e₂ (fun r : Fin l ↦ enc (fun i ↦ (e₁.symm ∘ y) i r))) :=
    (isPliableEncoding_comp_equiv e₁ e₂).mpr (henc.pi l)
  exact (pliableMinSize_le_iff_exists_encoding (Nat.one_le_pow l k hk) hU
    (Fintype.card_fin _)).mpr ⟨_, hcomp⟩

/-- Convergence of the pliable rate sequence to the optimal pliable rate:
`pliableRate U k → pliableOptRate U` as `k → ∞`. -/
theorem tendsto_pliableRate_pliableOptRate {m : ℕ} {U : Finset (Finset (Fin m))}
    (hU : IsProperReceiverSet U) :
    Tendsto (fun k : ℕ ↦ pliableRate U k) atTop (𝓝 (pliableOptRate U)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun c hc ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hle : pliableOptRate U ≤ pliableRate U k := by
      rw [pliableOptRate_def]
      exact csInf_le (bddBelow_pliableRate_image hU) ⟨k, hk, rfl⟩
    exact ha.trans_le hle
  · set d : ℝ := (pliableOptRate U + c) / 2
    have hopt_lt : pliableOptRate U < d := by dsimp only [d]; linarith
    have hd_lt : d < c := by dsimp only [d]; linarith
    rw [pliableOptRate_def] at hopt_lt
    obtain ⟨_, ⟨b, hb2_mem, rfl⟩, hb_lt⟩ :=
      (csInf_lt_iff (bddBelow_pliableRate_image hU) ⟨pliableRate U 2, 2, by simp, rfl⟩).mp
        hopt_lt
    have hb2 : 2 ≤ b := hb2_mem
    have hb_nonneg : 0 ≤ pliableRate U b := pliableRate_nonneg hb2 hU
    have hlogb_pos : 0 < Real.log (b : ℝ) := log_natCast_pos hb2
    have htend_inv : Tendsto (fun k : ℕ ↦ Real.log (b : ℝ) / Real.log (k : ℝ) * d)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ Real.log (b : ℝ) / Real.log (k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      simpa using h0.mul_const d
    filter_upwards [eventually_ge_atTop 2,
      htend_inv (Iio_mem_nhds (sub_pos.mpr hd_lt))] with k hk hsmall
    let l : ℕ := Nat.clog b k
    have hl_pos : 1 ≤ l := Nat.clog_pos (by omega) (by omega)
    have hbl_sub_lt_k : b ^ (l - 1) < k :=
      (Nat.lt_clog_iff_pow_lt (by omega : 1 < b)).mp (by omega)
    have hbl_le_bk : b ^ l ≤ b * k := by
      calc b ^ l = b * b ^ (l - 1) := by
            conv_lhs => rw [show l = 1 + (l - 1) by omega, pow_add, pow_one]
        _ ≤ b * k := Nat.mul_le_mul_left b hbl_sub_lt_k.le
    have hmin_le : pliableMinSize U k ≤ (pliableMinSize U b) ^ l :=
      (pliableMinSize_mono (by omega : 1 ≤ k) (Nat.le_pow_clog (by omega) k) hU).trans
        (pliableMinSize_pow_le (by omega : 1 ≤ b) hU l)
    have hlogk_pos : 0 < Real.log (k : ℝ) := log_natCast_pos hk
    have hmin_pos : (0 : ℝ) < (pliableMinSize U k : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_pliableMinSize (by omega) hU))
    have hlog_min_le : Real.log (pliableMinSize U k : ℝ) ≤
        (l : ℝ) * Real.log (pliableMinSize U b : ℝ) :=
      (Real.log_le_log hmin_pos (by exact_mod_cast hmin_le)).trans_eq (Real.log_pow _ l)
    have hl_logb_le : (l : ℝ) * Real.log (b : ℝ) ≤ Real.log (b : ℝ) + Real.log (k : ℝ) := by
      calc (l : ℝ) * Real.log (b : ℝ)
          = Real.log ((b ^ l : ℕ) : ℝ) := by push_cast; exact (Real.log_pow _ l).symm
        _ ≤ Real.log ((b : ℝ) * (k : ℝ)) :=
          Real.log_le_log (by exact_mod_cast Nat.pow_pos (by omega : 0 < b))
            (by exact_mod_cast hbl_le_bk)
        _ = Real.log (b : ℝ) + Real.log (k : ℝ) :=
          Real.log_mul (by exact_mod_cast (by omega : 0 < b) : (0 : ℝ) < b).ne'
            (by exact_mod_cast (by omega : 0 < k) : (0 : ℝ) < k).ne'
    have hrate_k_le : pliableRate U k ≤
        (1 + Real.log (b : ℝ) / Real.log (k : ℝ)) * pliableRate U b := by
      rw [pliableRate_def, div_le_iff₀ hlogk_pos]
      have hcoef : (l : ℝ) * Real.log (b : ℝ) ≤
          (1 + Real.log (b : ℝ) / Real.log (k : ℝ)) * Real.log (k : ℝ) := by
        rw [add_mul, one_mul, div_mul_cancel₀ _ hlogk_pos.ne']; linarith
      calc Real.log (pliableMinSize U k : ℝ)
          ≤ (l : ℝ) * Real.log (pliableMinSize U b : ℝ) := hlog_min_le
        _ = (l : ℝ) * Real.log (b : ℝ) * pliableRate U b := by
          rw [pliableRate_def]; field_simp [hlogb_pos.ne']
        _ ≤ (1 + Real.log (b : ℝ) / Real.log (k : ℝ)) * Real.log (k : ℝ) * pliableRate U b :=
          mul_le_mul_of_nonneg_right hcoef hb_nonneg
        _ = (1 + Real.log (b : ℝ) / Real.log (k : ℝ)) * pliableRate U b * Real.log (k : ℝ) := by
          ring
    have hbd_d : (1 + Real.log (b : ℝ) / Real.log (k : ℝ)) * pliableRate U b ≤
        (1 + Real.log (b : ℝ) / Real.log (k : ℝ)) * d :=
      mul_le_mul_of_nonneg_left hb_lt.le
        (add_nonneg zero_le_one (div_nonneg hlogb_pos.le hlogk_pos.le))
    have hsmall' : Real.log (b : ℝ) / Real.log (k : ℝ) * d < c - d := hsmall
    linarith

/-- Equality of the infimal and asymptotic pliable index coding rates: `β_*(U) = β_∞(U)`. -/
theorem pliableOptRate_eq_pliableAsympRate {m : ℕ} {U : Finset (Finset (Fin m))}
    (hU : IsProperReceiverSet U) :
    pliableOptRate U = pliableAsympRate U :=
  (tendsto_pliableRate_pliableOptRate hU).liminf_eq.symm

/-- If a rate-`1` pliable code exists at alphabet size `k ≥ 2`, then for every power `k ^ l`
(`1 ≤ l`), both the VP rate and the pliable rate equal `1`. -/
theorem vpRate_pow_eq_one_of_pliableRate_eq_one {m k l : ℕ} {U : Finset (Finset (Fin m))}
    (hUne : U.Nonempty) (hU : IsProperReceiverSet U) (hk : 2 ≤ k) (hl : 1 ≤ l)
    (h1 : pliableRate U k = 1) :
    vpRate U (k ^ l) = 1 ∧ pliableRate U (k ^ l) = 1 := by
  have hk_pow_ge : 2 ≤ k ^ l := by
    calc 2 ≤ k := hk
      _ = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ l := Nat.pow_le_pow_right (by omega) hl
  have hvp_ge : 1 ≤ vpRate U (k ^ l) := one_le_vpRate hUne hU hk_pow_ge
  have hvp_le : vpRate U (k ^ l) ≤ pliableRate U (k ^ l) :=
    vpRate_le_pliableRate hk_pow_ge hU
  have hlog_eq : Real.log (pliableMinSize U k : ℝ) = Real.log (k : ℝ) := by
    rw [pliableRate_def, div_eq_one_iff_eq (log_natCast_pos hk).ne'] at h1
    exact h1
  have hmin_eq : pliableMinSize U k = k := by
    have hmin_pos : (0 : ℝ) < (pliableMinSize U k : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_pliableMinSize (by omega) hU))
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.mpr hmin_pos) (Set.mem_Ioi.mpr hk_pos) hlog_eq
  have hpow_le : pliableMinSize U (k ^ l) ≤ k ^ l := by
    simpa [hmin_eq] using pliableMinSize_pow_le (by omega : 1 ≤ k) hU l
  have hpl_le : pliableRate U (k ^ l) ≤ 1 := by
    rw [pliableRate_def, div_le_one (log_natCast_pos hk_pow_ge)]
    have hmin_pow_pos : (0 : ℝ) < (pliableMinSize U (k ^ l) : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_pliableMinSize (by omega) hU))
    exact Real.log_le_log hmin_pow_pos (by exact_mod_cast hpow_le)
  exact ⟨by linarith, by linarith⟩

/-- The collection `singletonReceivers m = { {i} | i : Fin m }` of all singleton-side-information
receivers on `m` messages. -/
def singletonReceivers (m : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.image (fun i : Fin m ↦ ({i} : Finset (Fin m)))

/-- Definitional unfolding of `InformationTheory.singletonReceivers`. -/
lemma singletonReceivers_def (m : ℕ) :
    singletonReceivers m = Finset.univ.image (fun i : Fin m ↦ ({i} : Finset (Fin m))) := rfl

/-- Membership characterization for `InformationTheory.singletonReceivers`. -/
@[simp] theorem mem_singletonReceivers_iff {m : ℕ} {H : Finset (Fin m)} :
    H ∈ singletonReceivers m ↔ ∃ i : Fin m, H = {i} := by
  simp only [singletonReceivers_def, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

/-- `singletonReceivers m` is a proper receiver set whenever `2 ≤ m`. -/
theorem isProperReceiverSet_singletonReceivers {m : ℕ} (hm : 2 ≤ m) :
    IsProperReceiverSet (singletonReceivers m) := by
  intro H hH heq
  obtain ⟨i, rfl⟩ := mem_singletonReceivers_iff.mp hH
  have hcard := congrArg Finset.card heq
  simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- `singletonReceivers m` is nonempty whenever `1 ≤ m`. -/
theorem singletonReceivers_nonempty {m : ℕ} (hm : 1 ≤ m) :
    (singletonReceivers m).Nonempty :=
  ⟨{⟨0, hm⟩}, mem_singletonReceivers_iff.mpr ⟨⟨0, hm⟩, rfl⟩⟩

private lemma exists_derangement_pair {m : ℕ} (hm : 3 ≤ m) {f : Fin m → Fin m}
    (hf : ∀ r, f r ≠ r) :
    ∃ u v : Fin m, f v ≠ f u ∧ f v ≠ u := by
  let u : Fin m := ⟨0, by omega⟩
  let v : Fin m := f u
  have huv : v ≠ u := hf u
  by_cases hfv : f v = u
  · have hlt : ({u, v} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
      have hle : ({u, v} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    have hne_univ : ({u, v} : Finset (Fin m)) ≠ Finset.univ := fun heq ↦ by
      rw [heq] at hlt; exact lt_irrefl _ hlt
    obtain ⟨w, hw⟩ := exists_notMem_of_ne_univ hne_univ
    have hwu : w ≠ u := fun h ↦ hw (Finset.mem_insert.mpr (Or.inl h))
    have hwv : w ≠ v := fun h ↦ hw (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
    by_cases hfwu : f w = u
    · exact ⟨w, u, by rw [hfwu]; exact huv, fun h ↦ hwv h.symm⟩
    · by_cases hfwv : f w = v
      · exact ⟨w, v, by rw [hfwv, hfv]; exact huv.symm, fun h ↦ hwu (hfv.symm.trans h).symm⟩
      · exact ⟨u, w, hfwv, hfwu⟩
  · exact ⟨u, v, fun h ↦ hf v h, hfv⟩

/-- For `3 ≤ m` and `2 ≤ k`, the optimal pliable broadcast size for `singletonReceivers m` over
`Fin k` is `k ^ 2`. -/
theorem pliableMinSize_singletonReceivers_eq {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) :
    pliableMinSize (singletonReceivers m) k = k ^ 2 := by
  classical
  have hU : IsProperReceiverSet (singletonReceivers m) :=
    isProperReceiverSet_singletonReceivers (by omega)
  apply le_antisymm
  · let i₀ : Fin m := ⟨0, by omega⟩
    let i₁ : Fin m := ⟨1, by omega⟩
    have hi01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
    let enc : (Fin m → Fin k) → Fin k × Fin k := fun x ↦ (x i₀, x i₁)
    have henc : IsPliableEncoding (singletonReceivers m) enc := by
      intro H hH; obtain ⟨r, rfl⟩ := mem_singletonReceivers_iff.mp hH
      by_cases hr : r = i₀
      · subst hr; exact ⟨i₁, fun p ↦ p.1.2, by simpa using hi01.symm, fun _ ↦ rfl⟩
      · exact ⟨i₀, fun p ↦ p.1.1, by simpa using fun h ↦ hr h.symm, fun _ ↦ rfl⟩
    exact (pliableMinSize_le_iff_exists_encoding (by omega : 1 ≤ k) hU
      (by simp [sq] : Fintype.card (Fin k × Fin k) = k ^ 2)).mpr ⟨enc, henc⟩
  · obtain ⟨enc, henc⟩ := exists_isPliableEncoding_pliableMinSize (by omega : 1 ≤ k) hU
    have hch : ∀ r : Fin m, ∃ i : Fin m, i ≠ r ∧
        ∀ x y : Fin m → Fin k, enc x = enc y → x r = y r → x i = y i := by
      intro r
      have hne : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
      obtain ⟨i, hi, heq⟩ := (isPliableEncoding_iff_forall_eq_of_eq_sideInfo.mp henc)
        {r} (mem_singletonReceivers_iff.mpr ⟨r, rfl⟩)
      exact ⟨i, by simpa using hi, fun x y henc' hxyr ↦
        heq x y henc' (fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; exact hxyr)⟩
    let f : Fin m → Fin m := fun r ↦ Classical.choose (hch r)
    have hf_ne : ∀ r, f r ≠ r := fun r ↦ (Classical.choose_spec (hch r)).1
    have hf_eq : ∀ r (x y : Fin m → Fin k),
        enc x = enc y → x r = y r → x (f r) = y (f r) :=
      fun r ↦ (Classical.choose_spec (hch r)).2
    obtain ⟨u, v, hfv_ne_fu, hfv_ne_u⟩ := exists_derangement_pair hm hf_ne
    let msg : (Fin 2 → Fin k) → (Fin m → Fin k) := fun w i ↦
      if i = f u then w 0 else if i = f v then w 1 else ⟨0, by omega⟩
    have hinj : Injective (fun w : Fin 2 → Fin k ↦ enc (msg w)) := by
      intro w₁ w₂ henc_eq
      have hmsg_u : msg w₁ u = msg w₂ u := by
        dsimp only [msg]
        rw [ite_eq_right (hf_ne u).symm, ite_eq_right (hf_ne u).symm,
          ite_eq_right hfv_ne_u.symm, ite_eq_right hfv_ne_u.symm]
      have hfu_eq := hf_eq u (msg w₁) (msg w₂) henc_eq hmsg_u
      have hw0 : w₁ 0 = w₂ 0 := by dsimp only [msg] at hfu_eq; simpa using hfu_eq
      have hmsg_v : msg w₁ v = msg w₂ v := by
        by_cases hvu : v = f u
        · rw [hvu]; exact hfu_eq
        · dsimp only [msg]
          rw [ite_eq_right hvu, ite_eq_right hvu,
            ite_eq_right (hf_ne v).symm, ite_eq_right (hf_ne v).symm]
      have hfv_eq := hf_eq v (msg w₁) (msg w₂) henc_eq hmsg_v
      have hw1 : w₁ 1 = w₂ 1 := by
        dsimp only [msg] at hfv_eq
        rw [ite_eq_right hfv_ne_fu, ite_eq_right hfv_ne_fu,
          ite_eq_left rfl, ite_eq_left rfl] at hfv_eq
        exact hfv_eq
      funext j; fin_cases j <;> [exact hw0; exact hw1]
    simpa using Fintype.card_le_of_injective _ hinj

/-- For `3 ≤ m` and `2 ≤ k`, the pliable rate of `singletonReceivers m` at alphabet size `k` is `2`.
-/
theorem pliableRate_singletonReceivers_eq {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) :
    pliableRate (singletonReceivers m) k = 2 := by
  rw [pliableRate_def, pliableMinSize_singletonReceivers_eq hm hk, Nat.cast_pow, Real.log_pow,
    Nat.cast_ofNat, mul_div_cancel_right₀ _ (log_natCast_pos hk).ne']

/-- For `3 ≤ m`, the optimal pliable rate of `singletonReceivers m` is `2`. -/
theorem pliableOptRate_singletonReceivers_eq {m : ℕ} (hm : 3 ≤ m) :
    pliableOptRate (singletonReceivers m) = 2 := by
  rw [pliableOptRate_def]
  have himg : (fun k : ℕ ↦ pliableRate (singletonReceivers m) k) '' {k : ℕ | 2 ≤ k} = {2} := by
    ext y; constructor
    · rintro ⟨k, hk, rfl⟩; exact Set.mem_singleton_iff.mpr (pliableRate_singletonReceivers_eq hm hk)
    · intro hy; rw [Set.mem_singleton_iff.mp hy]
      exact ⟨2, by simp, pliableRate_singletonReceivers_eq hm le_rfl⟩
  rw [himg, csInf_singleton]

/-- For `3 ≤ m`, the asymptotic pliable rate of `singletonReceivers m` is `2`. -/
theorem pliableAsympRate_singletonReceivers_eq {m : ℕ} (hm : 3 ≤ m) :
    pliableAsympRate (singletonReceivers m) = 2 := by
  rw [← pliableOptRate_eq_pliableAsympRate (isProperReceiverSet_singletonReceivers (by omega))]
  exact pliableOptRate_singletonReceivers_eq hm

/-- Concrete witness on `singletonReceivers 3` at `k = 2`: `pliableRate = 2` and
`1 ≤ vpRate ≤ 2`. -/
theorem pliableRate_and_vpRate_singletonReceivers_three :
    pliableRate (singletonReceivers 3) 2 = 2 ∧
      1 ≤ vpRate (singletonReceivers 3) 2 ∧ vpRate (singletonReceivers 3) 2 ≤ 2 := by
  have hU : IsProperReceiverSet (singletonReceivers 3) :=
    isProperReceiverSet_singletonReceivers (by omega)
  have hpl : pliableRate (singletonReceivers 3) 2 = 2 :=
    pliableRate_singletonReceivers_eq (by omega) le_rfl
  exact ⟨hpl, one_le_vpRate (singletonReceivers_nonempty (by omega)) hU le_rfl,
    (vpRate_le_pliableRate le_rfl hU).trans_eq hpl⟩

/-- Concrete witness on `singletonReceivers 2` at `k = 2`: both minimum sizes equal `2` and both
rates equal `1`. -/
theorem vpMinSize_and_pliableMinSize_singletonReceivers_two :
    vpMinSize (singletonReceivers 2) 2 = 2 ∧
      pliableMinSize (singletonReceivers 2) 2 = 2 ∧
      vpRate (singletonReceivers 2) 2 = 1 ∧
      pliableRate (singletonReceivers 2) 2 = 1 := by
  have hU : IsProperReceiverSet (singletonReceivers 2) :=
    isProperReceiverSet_singletonReceivers le_rfl
  have hvp_ge : 2 ≤ vpMinSize (singletonReceivers 2) 2 :=
    le_vpMinSize_of_nonempty (singletonReceivers_nonempty (by omega)) hU (by omega)
  have hvp_le_pl : vpMinSize (singletonReceivers 2) 2 ≤ pliableMinSize (singletonReceivers 2) 2 :=
    vpMinSize_le_pliableMinSize (by omega) hU
  let enc : (Fin 2 → Fin 2) → Fin 2 := fun x ↦ x 0 + x 1
  have henc : IsPliableEncoding (singletonReceivers 2) enc := by
    intro H hH
    obtain ⟨r, rfl⟩ := mem_singletonReceivers_iff.mp hH
    fin_cases r
    · refine ⟨1, fun p ↦ p.1 - p.2 ⟨0, Finset.mem_singleton_self 0⟩, by decide, fun x ↦ ?_⟩
      exact add_sub_cancel_left (x 0) (x 1)
    · refine ⟨0, fun p ↦ p.1 - p.2 ⟨1, Finset.mem_singleton_self 1⟩, by decide, fun x ↦ ?_⟩
      exact add_sub_cancel_right (x 0) (x 1)
  have hpl_le : pliableMinSize (singletonReceivers 2) 2 ≤ 2 :=
    (pliableMinSize_le_iff_exists_encoding (by omega) hU (Fintype.card_fin 2)).mpr ⟨enc, henc⟩
  have hvp_eq : vpMinSize (singletonReceivers 2) 2 = 2 := by omega
  have hpl_eq : pliableMinSize (singletonReceivers 2) 2 = 2 := by omega
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (log_natCast_pos le_rfl).ne'
  refine ⟨hvp_eq, hpl_eq, ?_, ?_⟩
  · rw [vpRate_def, hvp_eq, Nat.cast_ofNat, div_self hlog2]
  · rw [pliableRate_def, hpl_eq, Nat.cast_ofNat, div_self hlog2]

end GeneralTheorems

end InformationTheory
