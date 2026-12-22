module

public import PaperLib.SetTheory.AntiFoundation.GraphPictures

/-!
# Definable Class Models, Rieger's Theorem, and $\omega$-Standardness

This module develops Rieger's class-model theorem (1957) and $\omega$-standardness of full
definable class models inside any model `(V : Type u) [Language.set.Structure V]` of
`zfcMinusTheory`:

1. **Definable class structures and Rieger's theorem**: `classDom`, `IsRiegerClass`,
   `classChildren`, `realizeClassSet`, `IsRiegerClass.nonempty`, and
   `IsRiegerClass.model_zfcMinusTheory`.
2. **Internal set operations and $\omega$-standardness of Rieger class models**:
   `emptySet_classModel`, `pairSet_classModel`, `singletonSet_classModel`, `succSet_classModel`,
   `unionSet_classModel`, `riegerOmegaEquiv`, `riegerOmegaEquiv_zero`, `riegerOmegaEquiv_succ`, and
   `riegerOmegaEquiv_mem_iff`.

## Main declarations

* `FirstOrder.Language.classDom`, `IsRiegerClass`, `classChildren`, `realizeClassSet`,
  `IsRiegerClass.nonempty`, `IsRiegerClass.model_zfcMinusTheory`.
* `FirstOrder.Language.emptySet_classModel`, `pairSet_classModel`, `singletonSet_classModel`,
  `succSet_classModel`, `unionSet_classModel`.
* `FirstOrder.Language.riegerOmegaEquiv`, `riegerOmegaEquiv_zero`, `riegerOmegaEquiv_succ`,
  `riegerOmegaEquiv_mem_iff`.

## References

* Daheng Ju, *A new kind of anti-foundation axioms*, arXiv:2608.21682 (2026) (source licensed
  under CC BY 4.0).
-/

public section

universe u

open FirstOrder

namespace FirstOrder.Language

open Structure

/-! ### 1. Definable class structures and Rieger's theorem -/

/-- Domain subtype `{x : V // dom.Realize Empty.elim ![x]}` of a 1-ary definable class `dom`
inside an $\mathcal{L}_\in$-structure `V`. -/
abbrev classDom (V : Type u) [Language.set.Structure V]
    (dom : Language.set.BoundedFormula Empty 1) : Type u :=
  {x : V // dom.Realize Empty.elim ![x]}

/-- Membership in `classSetStructure V dom mem` on `classDom V dom` unfolds to `mem.Realize`. -/
@[simp]
theorem classDom_setMem_iff {V : Type u} [Language.set.Structure V]
    {dom : Language.set.BoundedFormula Empty 1} {mem : Language.set.BoundedFormula Empty 2}
    {a b : classDom V dom} :
    @setMem (classDom V dom) (classSetStructure V dom mem) a b ↔
      mem.Realize Empty.elim ![a.val, b.val] := by
  let _ := classSetStructure V dom mem
  exact relMap_memSymb_setStructureOfRel
    (fun (x y : classDom V dom) ↦ mem.Realize Empty.elim ![x.val, y.val]) ![a, b]

/-- Rieger's three class-model hypotheses for `(dom, mem)` inside `V`:
(1) extensionality on `classDom V dom`,
(2) set-likeness of `mem`-predecessors, and
(3) full realization of every internal set whose elements satisfy `dom`. -/
def IsRiegerClass (V : Type u) [Language.set.Structure V]
    (dom : Language.set.BoundedFormula Empty 1)
    (mem : Language.set.BoundedFormula Empty 2) : Prop :=
  (∀ x y : classDom V dom,
      (∀ z : classDom V dom,
        mem.Realize Empty.elim ![z.val, x.val] ↔ mem.Realize Empty.elim ![z.val, y.val]) → x = y) ∧
    (∀ x : classDom V dom,
      ∃ s : V, ∀ z : classDom V dom, mem.Realize Empty.elim ![z.val, x.val] ↔ z.val ∈ₛ s) ∧
    (∀ s : V, (∀ w : V, w ∈ₛ s → dom.Realize Empty.elim ![w]) →
      ∃ x : classDom V dom,
        ∀ z : classDom V dom, mem.Realize Empty.elim ![z.val, x.val] ↔ z.val ∈ₛ s)

theorem isRiegerClass_iff {V : Type u} [Language.set.Structure V]
    {dom : Language.set.BoundedFormula Empty 1} {mem : Language.set.BoundedFormula Empty 2} :
    IsRiegerClass V dom mem ↔
      (∀ x y : classDom V dom,
          (∀ z : classDom V dom,
            mem.Realize Empty.elim ![z.val, x.val] ↔
                mem.Realize Empty.elim ![z.val, y.val]) → x = y) ∧
        (∀ x : classDom V dom,
          ∃ s : V, ∀ z : classDom V dom, mem.Realize Empty.elim ![z.val, x.val] ↔ z.val ∈ₛ s) ∧
        (∀ s : V, (∀ w : V, w ∈ₛ s → dom.Realize Empty.elim ![w]) →
          ∃ x : classDom V dom,
            ∀ z : classDom V dom, mem.Realize Empty.elim ![z.val, x.val] ↔ z.val ∈ₛ s) :=
  Iff.rfl

/-- Extensionality projection of `IsRiegerClass`. -/
theorem IsRiegerClass.ext {V : Type u} [Language.set.Structure V]
    {dom : Language.set.BoundedFormula Empty 1} {mem : Language.set.BoundedFormula Empty 2}
    (hR : IsRiegerClass V dom mem) {x y : classDom V dom}
    (h : ∀ z : classDom V dom,
      mem.Realize Empty.elim ![z.val, x.val] ↔ mem.Realize Empty.elim ![z.val, y.val]) : x = y :=
  hR.1 x y h

/-- Set-likeness projection of `IsRiegerClass`. -/
theorem IsRiegerClass.set_like {V : Type u} [Language.set.Structure V]
    {dom : Language.set.BoundedFormula Empty 1} {mem : Language.set.BoundedFormula Empty 2}
    (hR : IsRiegerClass V dom mem) (x : classDom V dom) :
    ∃ s : V, ∀ z : classDom V dom, mem.Realize Empty.elim ![z.val, x.val] ↔ z.val ∈ₛ s :=
  hR.2.1 x

/-- Full subset-realization projection of `IsRiegerClass`. -/
theorem IsRiegerClass.realize_subset {V : Type u} [Language.set.Structure V]
    {dom : Language.set.BoundedFormula Empty 1} {mem : Language.set.BoundedFormula Empty 2}
    (hR : IsRiegerClass V dom mem) (s : V)
    (hs : ∀ w : V, w ∈ₛ s → dom.Realize Empty.elim ![w]) :
    ∃ x : classDom V dom,
      ∀ z : classDom V dom, mem.Realize Empty.elim ![z.val, x.val] ↔ z.val ∈ₛ s :=
  hR.2.2 s hs

section RiegerModel

private lemma foDefOn_dom {V : Type u} [Language.set.Structure V]
    (dom : Language.set.BoundedFormula Empty 1) {n : ℕ} (i : Fin n) :
    FODefOn V (fun xs : Fin n → V ↦ dom.Realize Empty.elim ![xs i]) :=
  (FODefOn.of_formula (BoundedFormula.plug1 dom i)).congr fun xs ↦
    BoundedFormula.realize_plug1 dom i Empty.elim xs

private lemma foDefOn_mem {V : Type u} [Language.set.Structure V]
    (mem : Language.set.BoundedFormula Empty 2) {n : ℕ} (i j : Fin n) :
    FODefOn V (fun xs : Fin n → V ↦ mem.Realize Empty.elim ![xs i, xs j]) :=
  (FODefOn.of_formula (BoundedFormula.plug2 mem i j)).congr fun xs ↦
    BoundedFormula.realize_plug2 mem i j Empty.elim xs

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
variable {dom : Language.set.BoundedFormula Empty 1} {mem : Language.set.BoundedFormula Empty 2}

/-- External set in `V` collecting all `w : V` satisfying `dom` with `mem(w, x.1)`. -/
noncomputable def classChildren (hR : IsRiegerClass V dom mem) (x : classDom V dom) : V :=
  FODefOn.sepSet hV ((foDefOn_dom dom 1).and (foDefOn_mem mem 1 0)) ![x.val]
    (Classical.choose (hR.set_like x))

theorem setMem_classChildren_iff (hR : IsRiegerClass V dom mem) {x : classDom V dom} {w : V} :
    w ∈ₛ classChildren hV hR x ↔
      dom.Realize Empty.elim ![w] ∧ mem.Realize Empty.elim ![w, x.val] := by
  dsimp only [classChildren]
  rw [FODefOn.setMem_sepSet_iff]
  have hs := Classical.choose_spec (hR.set_like x)
  have h0 : (Fin.snoc (![x.val] : Fin 1 → V) w : Fin 2 → V) 0 = x.val := by simp
  have h1 : (Fin.snoc (![x.val] : Fin 1 → V) w : Fin 2 → V) 1 = w := rfl
  rw [h0, h1]
  exact ⟨fun ⟨_, hw, hm⟩ ↦ ⟨hw, hm⟩, fun ⟨hw, hm⟩ ↦ ⟨(hs ⟨w, hw⟩).mp hm, hw, hm⟩⟩

@[simp]
theorem val_setMem_classChildren_iff (hR : IsRiegerClass V dom mem)
    {x z : classDom V dom} :
    z.val ∈ₛ classChildren hV hR x ↔ mem.Realize Empty.elim ![z.val, x.val] := by
  rw [setMem_classChildren_iff]
  exact ⟨fun ⟨_, hm⟩ ↦ hm, fun hm ↦ ⟨z.property, hm⟩⟩

theorem dom_of_setMem_classChildren (hR : IsRiegerClass V dom mem)
    {x : classDom V dom} {w : V} (hw : w ∈ₛ classChildren hV hR x) :
    dom.Realize Empty.elim ![w] :=
  ((setMem_classChildren_iff hV hR).mp hw).1

@[simp]
theorem classChildren_inj (hR : IsRiegerClass V dom mem) {x y : classDom V dom} :
    classChildren hV hR x = classChildren hV hR y ↔ x = y := by
  refine ⟨fun heq ↦ hR.ext fun z ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [← val_setMem_classChildren_iff hV hR, heq, val_setMem_classChildren_iff hV hR]

private lemma eq_classChildren_iff (hR : IsRiegerClass V dom mem)
    {x : classDom V dom} {c : V} :
    c = classChildren hV hR x ↔
      ∀ w : V, w ∈ₛ c ↔ dom.Realize Empty.elim ![w] ∧ mem.Realize Empty.elim ![w, x.val] :=
  ⟨fun h w ↦ by subst h; rw [setMem_classChildren_iff],
    fun h ↦ ext_of_model hV fun w ↦ (h w).trans (setMem_classChildren_iff hV hR).symm⟩

/-- Realization of an internal set `s : V` as the unique element of `classDom V dom` whose
`mem`-elements are `{z : classDom V dom | z.1 ∈ₛ s}`. -/
noncomputable def realizeClassSet (hR : IsRiegerClass V dom mem) (s : V) : classDom V dom :=
  let sDom := FODefOn.sepSet hV (foDefOn_dom dom 0) ![] s
  have hsDom : ∀ w : V, w ∈ₛ sDom → dom.Realize Empty.elim ![w] := fun w hw ↦ by
    have h := (FODefOn.setMem_sepSet_iff (hV := hV)).mp hw
    exact h.2
  Classical.choose (hR.realize_subset sDom hsDom)

@[simp]
theorem mem_realizeClassSet_iff (hR : IsRiegerClass V dom mem) {s : V} {z : classDom V dom} :
    mem.Realize Empty.elim ![z.val, (realizeClassSet hV hR s).val] ↔ z.val ∈ₛ s := by
  dsimp only [realizeClassSet]
  set sDom := FODefOn.sepSet hV (foDefOn_dom dom 0) ![] s
  have hsDom : ∀ w : V, w ∈ₛ sDom → dom.Realize Empty.elim ![w] := fun w hw ↦
    ((FODefOn.setMem_sepSet_iff (hV := hV)).mp hw).2
  rw [Classical.choose_spec (hR.realize_subset sDom hsDom) z, FODefOn.setMem_sepSet_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, z.property⟩⟩

@[simp]
theorem realizeClassSet_classChildren (hR : IsRiegerClass V dom mem) (x : classDom V dom) :
    realizeClassSet hV hR (classChildren hV hR x) = x :=
  hR.ext fun z ↦ by rw [mem_realizeClassSet_iff, val_setMem_classChildren_iff]

theorem classChildren_realizeClassSet (hR : IsRiegerClass V dom mem) {s : V}
    (hs : ∀ w : V, w ∈ₛ s → dom.Realize Empty.elim ![w]) :
    classChildren hV hR (realizeClassSet hV hR s) = s := by
  refine ext_of_model hV fun w ↦ ?_
  rw [setMem_classChildren_iff]
  refine ⟨fun ⟨hw, hm⟩ ↦ ?_, fun hws ↦ ⟨hs w hws, ?_⟩⟩
  · exact (mem_realizeClassSet_iff hV hR (z := ⟨w, hw⟩)).mp hm
  · exact (mem_realizeClassSet_iff hV hR (z := ⟨w, hs w hws⟩)).mpr hws

private lemma eq_val_realizeClassSet_iff (hR : IsRiegerClass V dom mem) {s y : V} :
    y = (realizeClassSet hV hR s).val ↔
      dom.Realize Empty.elim ![y] ∧
        ∀ z : V, dom.Realize Empty.elim ![z] → (mem.Realize Empty.elim ![z, y] ↔ z ∈ₛ s) := by
  refine ⟨fun h ↦ ?_, fun ⟨hy, hmem⟩ ↦ ?_⟩
  · subst h
    exact ⟨(realizeClassSet hV hR s).property, fun z hz ↦
      mem_realizeClassSet_iff hV hR (z := ⟨z, hz⟩)⟩
  · have heq : (⟨y, hy⟩ : classDom V dom) = realizeClassSet hV hR s :=
      hR.ext fun z ↦ (hmem z.val z.property).trans (mem_realizeClassSet_iff hV hR).symm
    exact congrArg Subtype.val heq

include hV in
/-- Every Rieger class over a model `V ⊨ zfcMinusTheory` is nonempty (realizing `emptySet hV`). -/
theorem IsRiegerClass.nonempty (hR : IsRiegerClass V dom mem) : Nonempty (classDom V dom) :=
  ⟨realizeClassSet hV hR (emptySet hV)⟩

private lemma foDefOn_eq_val_realizeClassSet (hR : IsRiegerClass V dom mem) :
    FODefOn V (fun xs : Fin 2 → V ↦ xs 1 = (realizeClassSet hV hR (xs 0)).val) := by
  refine FODefOn.congr (fun _ ↦ (eq_val_realizeClassSet_iff hV hR).symm) ?_
  have hall : FODefOn V (fun xs : Fin 2 → V ↦
      ∀ z : V, dom.Realize Empty.elim ![z] → (mem.Realize Empty.elim ![z, xs 1] ↔ z ∈ₛ xs 0)) :=
    FODefOn.congr (fun _ ↦ Iff.rfl)
      (FODefOn.all ((foDefOn_dom dom 2).imp ((foDefOn_mem mem 2 1).iff (FODefOn.of_mem 2 0))))
  exact (foDefOn_dom dom 1).and hall

private noncomputable def riegerPowSet (hR : IsRiegerClass V dom mem) (x : classDom V dom) : V :=
  FODefOn.imageSet hV (foDefOn_eq_val_realizeClassSet hV hR) ![]
    (powersetSet hV (classChildren hV hR x))
    (fun B _ y₁ y₂ h1 h2 ↦ by
      have h1' : y₁ = (realizeClassSet hV hR B).val := by simpa using h1
      have h2' : y₂ = (realizeClassSet hV hR B).val := by simpa using h2
      exact h1'.trans h2'.symm)

private lemma setMem_riegerPowSet_iff (hR : IsRiegerClass V dom mem)
    {x : classDom V dom} {y : V} :
    y ∈ₛ riegerPowSet hV hR x ↔
      ∃ B : V, B ∈ₛ powersetSet hV (classChildren hV hR x) ∧ y = (realizeClassSet hV hR B).val := by
  dsimp only [riegerPowSet]
  rw [FODefOn.setMem_imageSet_iff]
  refine ⟨fun ⟨B, hB, hy⟩ ↦ ⟨B, hB, by simpa using hy⟩,
    fun ⟨B, hB, hy⟩ ↦ ⟨B, hB, by simpa using hy⟩⟩

private def riegerSuccStep (dom : Language.set.BoundedFormula Empty 1)
    (mem : Language.set.BoundedFormula Empty 2) (hV : V ⊨ zfcMinusTheory)
    (xs : Fin 3 → V) : Prop :=
  (dom.Realize Empty.elim ![xs 1] ∧ dom.Realize Empty.elim ![xs 2] ∧
      ∀ w : V, dom.Realize Empty.elim ![w] →
        (mem.Realize Empty.elim ![w, xs 2] ↔ (mem.Realize Empty.elim ![w, xs 1] ∨ w = xs 1))) ∨
    (¬ dom.Realize Empty.elim ![xs 1] ∧ xs 2 = emptySet hV)

private lemma foDefOn_riegerSuccStep : FODefOn V (riegerSuccStep dom mem hV) := by
  refine FODefOn.or ?_ ((foDefOn_dom dom 1).not.and (FODefOn.eq_emptySet hV 2))
  have hall : FODefOn V (fun xs : Fin 3 → V ↦
      ∀ w : V, dom.Realize Empty.elim ![w] →
        (mem.Realize Empty.elim ![w, xs 2] ↔ (mem.Realize Empty.elim ![w, xs 1] ∨ w = xs 1))) :=
    FODefOn.congr (fun _ ↦ Iff.rfl)
      (FODefOn.all ((foDefOn_dom dom 3).imp
        ((foDefOn_mem mem 3 2).iff ((foDefOn_mem mem 3 1).or (FODefOn.of_eq 3 1)))))
  exact (foDefOn_dom dom 1).and ((foDefOn_dom dom 2).and hall)

private lemma riegerSuccStep_existsUnique (hR : IsRiegerClass V dom mem)
    (k y : V) : ∃! z : V, riegerSuccStep dom mem hV (Fin.snoc (Fin.snoc ![] k) y |>
      fun p ↦ Fin.snoc p z) := by
  by_cases hy : dom.Realize Empty.elim ![y]
  · let yM : classDom V dom := ⟨y, hy⟩
    let sy := insertSet hV y (classChildren hV hR yM)
    let zM := realizeClassSet hV hR sy
    have hspec : ∀ z : V,
        riegerSuccStep dom mem hV (Fin.snoc (Fin.snoc (Fin.snoc ![] k) y) z) ↔ z = zM.val := by
      intro z
      have h0 :
          (Fin.snoc (Fin.snoc (Fin.snoc (![] : Fin 0 → V) k) y) z : Fin 3 → V) 1 = y := by simp
      have h2 :
          (Fin.snoc (Fin.snoc (Fin.snoc (![] : Fin 0 → V) k) y) z : Fin 3 → V) 2 = z := rfl
      dsimp only [riegerSuccStep]
      rw [h0, h2, eq_val_realizeClassSet_iff hV hR (s := sy)]
      constructor
      · rintro (⟨-, hz, hw⟩ | ⟨hny, -⟩)
        · refine ⟨hz, fun w hwd ↦ (hw w hwd).trans ?_⟩
          rw [setMem_insertSet_iff, setMem_classChildren_iff]
          exact ⟨fun h ↦ h.elim (fun hm ↦ Or.inr ⟨hwd, hm⟩) Or.inl,
            fun h ↦ h.elim Or.inr (fun ⟨_, hm⟩ ↦ Or.inl hm)⟩
        · exact (hny hy).elim
      · rintro ⟨hz, hw⟩
        refine Or.inl ⟨hy, hz, fun w hwd ↦ (hw w hwd).trans ?_⟩
        rw [setMem_insertSet_iff, setMem_classChildren_iff]
        exact ⟨fun h ↦ h.elim Or.inr (fun ⟨_, hm⟩ ↦ Or.inl hm),
          fun h ↦ h.elim (fun hm ↦ Or.inr ⟨hwd, hm⟩) Or.inl⟩
    exact ⟨zM.val, (hspec zM.val).mpr rfl, fun z hz ↦ (hspec z).mp hz⟩
  · refine ⟨emptySet hV, Or.inr ⟨hy, rfl⟩, fun z hz ↦ ?_⟩
    rcases hz with ⟨hy', -⟩ | ⟨-, hz⟩
    · exact (hy hy').elim
    · exact hz

private noncomputable def riegerOmegaFn (hR : IsRiegerClass V dom mem) : V :=
  Classical.choose (exists_omegaSeq_of_formula hV (foDefOn_riegerSuccStep hV) ![]
    (realizeClassSet hV hR (emptySet hV)).val
    (fun k _ y ↦ riegerSuccStep_existsUnique hV hR k y))

private lemma riegerOmegaFn_spec (hR : IsRiegerClass V dom mem) :
    IsFn hV (riegerOmegaFn hV hR) ∧
      (∀ p : V, p ∈ₛ riegerOmegaFn hV hR →
        ∃ k y : V, k ∈ₛ omegaSet hV ∧ p = kuratowskiPair hV k y) ∧
      (∀ k : V, k ∈ₛ omegaSet hV → ∃ y : V, kuratowskiPair hV k y ∈ₛ riegerOmegaFn hV hR) ∧
      fnApp hV (riegerOmegaFn hV hR) (emptySet hV) =
        (realizeClassSet hV hR (emptySet hV)).val ∧
      ∀ k : V, k ∈ₛ omegaSet hV →
        riegerSuccStep dom mem hV
          (Fin.snoc (Fin.snoc (Fin.snoc ![] k) (fnApp hV (riegerOmegaFn hV hR) k))
            (fnApp hV (riegerOmegaFn hV hR) (succSet hV k))) :=
  (Classical.choose_spec (exists_omegaSeq_of_formula hV (foDefOn_riegerSuccStep hV) ![]
    (realizeClassSet hV hR (emptySet hV)).val
    (fun k _ y ↦ riegerSuccStep_existsUnique hV hR k y))).1

private lemma riegerOmegaFn_app_mem (hR : IsRiegerClass V dom mem) {k : V}
    (hk : k ∈ₛ omegaSet hV) :
    kuratowskiPair hV k (fnApp hV (riegerOmegaFn hV hR) k) ∈ₛ riegerOmegaFn hV hR := by
  have hsp := riegerOmegaFn_spec hV hR
  obtain ⟨y, hy⟩ := hsp.2.2.1 k hk
  rwa [fnApp_eq_of_mem hV hsp.1 hy]

private lemma riegerOmegaFn_dom (hR : IsRiegerClass V dom mem) {k : V}
    (hk : k ∈ₛ omegaSet hV) :
    dom.Realize Empty.elim ![fnApp hV (riegerOmegaFn hV hR) k] := by
  have hsp := riegerOmegaFn_spec hV hR
  let f := riegerOmegaFn hV hR
  let Q : V → V → Prop := fun f₀ n ↦
    ∃ y : V, kuratowskiPair hV n y ∈ₛ f₀ ∧ dom.Realize Empty.elim ![y]
  have hQ_def : FODefOn V (fun xs : Fin 2 → V ↦ Q (xs 0) (xs 1)) :=
    FODefOn.congr (fun _ ↦ Iff.rfl)
      (FODefOn.ex ((FODefOn.mem_kuratowskiPair hV 0 1 2).and (foDefOn_dom dom 2)))
  have h0 : Q f (emptySet hV) := by
    refine ⟨fnApp hV f (emptySet hV), riegerOmegaFn_app_mem hV hR (emptySet_mem_omegaSet hV), ?_⟩
    rw [hsp.2.2.2.1]
    exact (realizeClassSet hV hR (emptySet hV)).property
  have hstep : ∀ n : V, n ∈ₛ omegaSet hV → Q f n → Q f (succSet hV n) := by
    intro n hn ⟨y, hyn, hyd⟩
    have hy_eq : fnApp hV f n = y := fnApp_eq_of_mem hV hsp.1 hyn
    have hst := hsp.2.2.2.2 n hn
    rcases hst with ⟨-, hsucc_dom, -⟩ | ⟨hnot, -⟩
    · exact ⟨fnApp hV f (succSet hV n),
        riegerOmegaFn_app_mem hV hR (succSet_mem_omegaSet hV hn), hsucc_dom⟩
    · exact (hnot (hy_eq ▸ hyd)).elim
  obtain ⟨y, hyn, hyd⟩ := omegaSet_induction₁ hV Q hQ_def f h0 hstep k hk
  rwa [fnApp_eq_of_mem hV hsp.1 hyn]

private noncomputable def riegerOmegaRangeSet (hR : IsRiegerClass V dom mem) : V :=
  FODefOn.imageSet hV (FODefOn.mem_kuratowskiPair hV 0 1 2) ![riegerOmegaFn hV hR] (omegaSet hV)
    (fun k _ y₁ y₂ h1 h2 ↦ by
      have h1' : kuratowskiPair hV k y₁ ∈ₛ riegerOmegaFn hV hR := h1
      have h2' : kuratowskiPair hV k y₂ ∈ₛ riegerOmegaFn hV hR := h2
      exact (fnApp_eq_of_mem hV (riegerOmegaFn_spec hV hR).1 h1').symm.trans
        (fnApp_eq_of_mem hV (riegerOmegaFn_spec hV hR).1 h2'))

private lemma setMem_riegerOmegaRangeSet_iff (hR : IsRiegerClass V dom mem) {y : V} :
    y ∈ₛ riegerOmegaRangeSet hV hR ↔
      ∃ k : V, k ∈ₛ omegaSet hV ∧ kuratowskiPair hV k y ∈ₛ riegerOmegaFn hV hR := by
  dsimp only [riegerOmegaRangeSet]
  rw [FODefOn.setMem_imageSet_iff]
  rfl

private noncomputable def riegerPairM (hR : IsRiegerClass V dom mem)
    (y z : classDom V dom) : classDom V dom :=
  realizeClassSet hV hR
    (pairSet hV (realizeClassSet hV hR (singletonSet hV y.val)).val
      (realizeClassSet hV hR (pairSet hV y.val z.val)).val)

private lemma isKuratowskiPair_riegerPairM_iff (hR : IsRiegerClass V dom mem)
    {p y z : classDom V dom} :
    @IsKuratowskiPair (classDom V dom) (classSetStructure V dom mem) p y z ↔
      p = riegerPairM hV hR y z := by
  let _ := classSetStructure V dom mem
  let sM := realizeClassSet hV hR (singletonSet hV y.val)
  let tM := realizeClassSet hV hR (pairSet hV y.val z.val)
  have hsM : ∀ w : classDom V dom, w ∈ₛ sM ↔ w = y := fun w ↦ by
    rw [classDom_setMem_iff, mem_realizeClassSet_iff, setMem_singletonSet_iff, Subtype.ext_iff]
  have htM : ∀ w : classDom V dom, w ∈ₛ tM ↔ w = y ∨ w = z := fun w ↦ by
    rw [classDom_setMem_iff, mem_realizeClassSet_iff, setMem_pairSet_iff, Subtype.ext_iff,
      Subtype.ext_iff]
  constructor
  · rintro ⟨s, t, hs, ht, hp⟩
    have hse : s = sM := hR.ext fun w ↦ by
      rw [← classDom_setMem_iff, ← classDom_setMem_iff, hs, hsM]
    have hte : t = tM := hR.ext fun w ↦ by
      rw [← classDom_setMem_iff, ← classDom_setMem_iff, ht, htM]
    refine hR.ext fun w ↦ ?_
    rw [← classDom_setMem_iff, hp, hse, hte, Subtype.ext_iff, Subtype.ext_iff,
      ← setMem_pairSet_iff hV, ← mem_realizeClassSet_iff hV hR]
    rfl
  · rintro rfl
    refine ⟨sM, tM, hsM, htM, fun w ↦ ?_⟩
    rw [classDom_setMem_iff, riegerPairM, mem_realizeClassSet_iff, setMem_pairSet_iff,
      Subtype.ext_iff, Subtype.ext_iff]

private lemma foDefOn_classChildren_rel (dom : Language.set.BoundedFormula Empty 1)
    (mem : Language.set.BoundedFormula Empty 2) :
    FODefOn V (fun xs : Fin 2 → V ↦
      ∀ w : V, w ∈ₛ xs 1 ↔ dom.Realize Empty.elim ![w] ∧ mem.Realize Empty.elim ![w, xs 0]) :=
  FODefOn.all ((FODefOn.of_mem 2 1).iff ((foDefOn_dom dom 2).and (foDefOn_mem mem 2 0)))

private noncomputable def childrenFamilySet (hR : IsRiegerClass V dom mem)
    (x : classDom V dom) : V :=
  FODefOn.imageSet hV (foDefOn_classChildren_rel dom mem) ![] (classChildren hV hR x)
    (fun _ _ _ _ h1 h2 ↦ ext_of_model hV fun w ↦ (h1 w).trans (h2 w).symm)

private lemma setMem_childrenFamilySet_iff (hR : IsRiegerClass V dom mem)
    {x : classDom V dom} {c : V} :
    c ∈ₛ childrenFamilySet hV hR x ↔
      ∃ y : classDom V dom,
        @setMem (classDom V dom) (classSetStructure V dom mem) y x ∧
          c = classChildren hV hR y := by
  dsimp only [childrenFamilySet]
  rw [FODefOn.setMem_imageSet_iff]
  constructor
  · rintro ⟨y₀, hy₀, hc⟩
    obtain ⟨hyd, hym⟩ := (setMem_classChildren_iff hV hR).mp hy₀
    refine ⟨⟨y₀, hyd⟩, (classDom_setMem_iff).mpr hym, ?_⟩
    exact (eq_classChildren_iff hV hR (x := ⟨y₀, hyd⟩)).mpr hc
  · rintro ⟨y, hyx, rfl⟩
    refine ⟨y.val, (val_setMem_classChildren_iff hV hR).mpr (classDom_setMem_iff.mp hyx), ?_⟩
    exact (eq_classChildren_iff hV hR (x := y)).mp rfl

private def eqValRiegerPairPred (hR : IsRiegerClass V dom mem) (y₀ z₀ p₀ : V) : Prop :=
  ∃ s₀ t₀ sn pr sp : V,
    sn = singletonSet hV y₀ ∧
    pr = pairSet hV y₀ z₀ ∧
    s₀ = (realizeClassSet hV hR sn).val ∧
    t₀ = (realizeClassSet hV hR pr).val ∧
    sp = pairSet hV s₀ t₀ ∧
    p₀ = (realizeClassSet hV hR sp).val

private lemma eqValRiegerPairPred_iff (hR : IsRiegerClass V dom mem)
    {y z : classDom V dom} {p₀ : V} :
    eqValRiegerPairPred hV hR y.val z.val p₀ ↔ p₀ = (riegerPairM hV hR y z).val := by
  dsimp only [eqValRiegerPairPred, riegerPairM]
  exact ⟨fun ⟨_, _, _, _, _, h1, h2, h3, h4, h5, h6⟩ ↦ by
      rw [h6, h5, h3, h4, h1, h2],
    fun hp ↦ ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, hp⟩⟩

private lemma foDefOn_eqValRiegerPairPred (hR : IsRiegerClass V dom mem) :
    FODefOn V (fun xs : Fin 3 → V ↦ eqValRiegerPairPred hV hR (xs 0) (xs 1) (xs 2)) := by
  have hreal (a b : Fin 8) : FODefOn V (fun zs : Fin 8 → V ↦
      zs b = (realizeClassSet hV hR (zs a)).val) :=
    FODefOn.congr (fun _ ↦ Iff.rfl)
      (FODefOn.relabel ![a, b] (foDefOn_eq_val_realizeClassSet hV hR))
  exact FODefOn.congr (fun _ ↦ Iff.rfl)
    (FODefOn.ex (FODefOn.ex (FODefOn.ex (FODefOn.ex (FODefOn.ex
      ((FODefOn.eq_singletonSet hV 5 0).and
        ((FODefOn.eq_pairSet hV 6 0 1).and
          ((hreal 5 3).and
            ((hreal 6 4).and
              ((FODefOn.eq_pairSet hV 7 3 4).and (hreal 7 2)))))))))))

include hV in
/-- **Rieger's Theorem (1957)**: Every definable class
`(classDom V dom, classSetStructure V dom mem)` satisfying `IsRiegerClass V dom mem` inside a
model `V ⊨ zfcMinusTheory` is itself a first-order model of `zfcMinusTheory`. -/
theorem IsRiegerClass.model_zfcMinusTheory (hR : IsRiegerClass V dom mem) :
    @Theory.Model Language.set (classDom V dom) (classSetStructure V dom mem) zfcMinusTheory := by
  let _ := classSetStructure V dom mem
  refine mk_model_zfcMinusTheory ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- 1. Extensionality
    intro x y hxy
    exact hR.ext fun z ↦ by
      simpa only [classDom_setMem_iff] using hxy z
  · -- 2. Empty set
    refine ⟨realizeClassSet hV hR (emptySet hV), fun z hz ↦ ?_⟩
    rw [classDom_setMem_iff, mem_realizeClassSet_iff] at hz
    exact not_setMem_emptySet hV z.val hz
  · -- 3. Pairing
    intro x y
    refine ⟨realizeClassSet hV hR (pairSet hV x.val y.val), fun z ↦ ?_⟩
    rw [classDom_setMem_iff, mem_realizeClassSet_iff, setMem_pairSet_iff, Subtype.ext_iff,
      Subtype.ext_iff]
  · -- 4. Union
    intro x
    let uV := sUnionSet hV (childrenFamilySet hV hR x)
    refine ⟨realizeClassSet hV hR uV, fun z ↦ ?_⟩
    rw [classDom_setMem_iff, mem_realizeClassSet_iff, setMem_sUnionSet_iff]
    constructor
    · rintro ⟨c, hc, hzc⟩
      obtain ⟨y, hyx, rfl⟩ := (setMem_childrenFamilySet_iff hV hR).mp hc
      exact ⟨y, hyx, classDom_setMem_iff.mpr ((val_setMem_classChildren_iff hV hR).mp hzc)⟩
    · rintro ⟨y, hyx, hzy⟩
      exact ⟨classChildren hV hR y, (setMem_childrenFamilySet_iff hV hR).mpr ⟨y, hyx, rfl⟩,
        (val_setMem_classChildren_iff hV hR).mpr (classDom_setMem_iff.mp hzy)⟩
  · -- 5. Powerset
    intro x
    refine ⟨realizeClassSet hV hR (riegerPowSet hV hR x), fun z ↦ ?_⟩
    rw [classDom_setMem_iff, mem_realizeClassSet_iff, setMem_riegerPowSet_iff]
    constructor
    · rintro ⟨B, hBp, hzeq⟩ w hwz
      have hzeq' : z = realizeClassSet hV hR B := Subtype.ext hzeq
      rw [hzeq', classDom_setMem_iff, mem_realizeClassSet_iff] at hwz
      have hw_cx : w.val ∈ₛ classChildren hV hR x := (setMem_powersetSet_iff hV).mp hBp w.val hwz
      exact classDom_setMem_iff.mpr ((val_setMem_classChildren_iff hV hR).mp hw_cx)
    · intro hsub
      refine ⟨classChildren hV hR z, (setMem_powersetSet_iff hV).mpr fun u hu ↦ ?_, ?_⟩
      · obtain ⟨hud, hum⟩ := (setMem_classChildren_iff hV hR).mp hu
        have hux := hsub ⟨u, hud⟩ (classDom_setMem_iff.mpr hum)
        exact (val_setMem_classChildren_iff hV hR).mpr (classDom_setMem_iff.mp hux)
      · exact congrArg Subtype.val (realizeClassSet_classChildren hV hR z).symm
  · -- 6. Infinity
    have hsp := riegerOmegaFn_spec hV hR
    let IM := realizeClassSet hV hR (riegerOmegaRangeSet hV hR)
    let eM := realizeClassSet hV hR (emptySet hV)
    refine ⟨IM, ⟨eM, ?_, fun z hz ↦ ?_⟩, fun x hx ↦ ?_⟩
    · rw [classDom_setMem_iff, mem_realizeClassSet_iff, setMem_riegerOmegaRangeSet_iff]
      refine ⟨emptySet hV, emptySet_mem_omegaSet hV, ?_⟩
      have h0 := riegerOmegaFn_app_mem hV hR (emptySet_mem_omegaSet hV)
      rwa [hsp.2.2.2.1] at h0
    · rw [classDom_setMem_iff, mem_realizeClassSet_iff] at hz
      exact not_setMem_emptySet hV z.val hz
    · rw [classDom_setMem_iff, mem_realizeClassSet_iff, setMem_riegerOmegaRangeSet_iff] at hx
      obtain ⟨k, hk, hkx⟩ := hx
      have hfk_eq : fnApp hV (riegerOmegaFn hV hR) k = x.val := fnApp_eq_of_mem hV hsp.1 hkx
      let sM : classDom V dom :=
        ⟨fnApp hV (riegerOmegaFn hV hR) (succSet hV k),
          riegerOmegaFn_dom hV hR (succSet_mem_omegaSet hV hk)⟩
      refine ⟨sM, ?_, fun z ↦ ?_⟩
      · rw [classDom_setMem_iff, mem_realizeClassSet_iff, setMem_riegerOmegaRangeSet_iff]
        exact ⟨succSet hV k, succSet_mem_omegaSet hV hk,
          riegerOmegaFn_app_mem hV hR (succSet_mem_omegaSet hV hk)⟩
      · have hst := hsp.2.2.2.2 k hk
        rcases hst with ⟨-, -, hw⟩ | ⟨hnot, -⟩
        · rw [classDom_setMem_iff, classDom_setMem_iff, Subtype.ext_iff]
          have hwz := hw z.val z.property
          rwa [hfk_eq] at hwz
        · exact (hnot (hfk_eq ▸ x.property)).elim
  · -- 7. Choice
    intro x hx
    let cx := classChildren hV hR x
    let U := sUnionSet hV (childrenFamilySet hV hR x)
    obtain ⟨R, hRwo⟩ := zermelo_wellOrdering hV U
    obtain ⟨-, -, -, htri, hmin⟩ := (isStrictWellOrder_iff hV).mp hRwo
    let Pch : (Fin 3 → V) → Prop := fun xs ↦
      dom.Realize Empty.elim ![xs 1] ∧ dom.Realize Empty.elim ![xs 2] ∧
        ∃ z₀ : V, dom.Realize Empty.elim ![z₀] ∧ mem.Realize Empty.elim ![z₀, xs 1] ∧
          (∀ w : V, dom.Realize Empty.elim ![w] → mem.Realize Empty.elim ![w, xs 1] →
            ¬ (kuratowskiPair hV w z₀ ∈ₛ xs 0)) ∧
          eqValRiegerPairPred hV hR (xs 1) z₀ (xs 2)
    have hPch_def : FODefOn V Pch := by
      have hpair_rel : FODefOn V (fun ys : Fin 4 → V ↦
          eqValRiegerPairPred hV hR (ys 1) (ys 3) (ys 2)) :=
        FODefOn.congr (fun _ ↦ Iff.rfl)
          (FODefOn.relabel ![1, 3, 2] (foDefOn_eqValRiegerPairPred hV hR))
      have hmin_part : FODefOn V (fun ys : Fin 4 → V ↦
          ∀ w : V, dom.Realize Empty.elim ![w] → mem.Realize Empty.elim ![w, ys 1] →
            ¬ (kuratowskiPair hV w (ys 3) ∈ₛ ys 0)) :=
        FODefOn.all ((foDefOn_dom dom 4).imp ((foDefOn_mem mem 4 1).imp
          (FODefOn.mem_kuratowskiPair hV 0 4 3).not))
      have hex_part : FODefOn V (fun xs : Fin 3 → V ↦
          ∃ z₀ : V, dom.Realize Empty.elim ![z₀] ∧ mem.Realize Empty.elim ![z₀, xs 1] ∧
            (∀ w : V, dom.Realize Empty.elim ![w] → mem.Realize Empty.elim ![w, xs 1] →
              ¬ (kuratowskiPair hV w z₀ ∈ₛ xs 0)) ∧
            eqValRiegerPairPred hV hR (xs 1) z₀ (xs 2)) :=
        FODefOn.congr (fun _ ↦ Iff.rfl)
          (FODefOn.ex ((foDefOn_dom dom 3).and
            ((foDefOn_mem mem 3 1).and (hmin_part.and hpair_rel))))
      exact (foDefOn_dom dom 1).and ((foDefOn_dom dom 2).and hex_part)
    have hPch_uniq : ∀ y₀ : V, y₀ ∈ₛ cx → ∀ p₁ p₂ : V,
        Pch (Fin.snoc (Fin.snoc ![R] y₀) p₁) →
        Pch (Fin.snoc (Fin.snoc ![R] y₀) p₂) → p₁ = p₂ := by
      intro y₀ hy₀ p₁ p₂ hp₁ hp₂
      obtain ⟨hy₁, -, z₁, hz₁d, hz₁m, hz₁min, hpair₁⟩ := hp₁
      obtain ⟨-, -, z₂, hz₂d, hz₂m, hz₂min, hpair₂⟩ := hp₂
      have hyM_mem : @setMem (classDom V dom) _ ⟨y₀, hy₁⟩ x :=
        classDom_setMem_iff.mpr ((setMem_classChildren_iff hV hR).mp hy₀).2
      have hcy_U : ∀ w : V, w ∈ₛ classChildren hV hR ⟨y₀, hy₁⟩ → w ∈ₛ U := fun w hw ↦
        (setMem_sUnionSet_iff hV).mpr ⟨classChildren hV hR ⟨y₀, hy₁⟩,
          (setMem_childrenFamilySet_iff hV hR).mpr ⟨⟨y₀, hy₁⟩, hyM_mem, rfl⟩, hw⟩
      have hz₁U : z₁ ∈ₛ U := hcy_U z₁ ((setMem_classChildren_iff hV hR).mpr ⟨hz₁d, hz₁m⟩)
      have hz₂U : z₂ ∈ₛ U := hcy_U z₂ ((setMem_classChildren_iff hV hR).mpr ⟨hz₂d, hz₂m⟩)
      have hz_eq : z₁ = z₂ := by
        rcases htri z₁ z₂ hz₁U hz₂U with hlt | heq | hgt
        · exact (hz₂min z₁ hz₁d hz₁m hlt).elim
        · exact heq
        · exact (hz₁min z₂ hz₂d hz₂m hgt).elim
      subst hz_eq
      have hp₁_eq : p₁ = (riegerPairM hV hR ⟨y₀, hy₁⟩ ⟨z₁, hz₁d⟩).val :=
        (eqValRiegerPairPred_iff hV hR (y := ⟨y₀, hy₁⟩) (z := ⟨z₁, hz₁d⟩)).mp hpair₁
      have hp₂_eq : p₂ = (riegerPairM hV hR ⟨y₀, hy₁⟩ ⟨z₁, hz₁d⟩).val :=
        (eqValRiegerPairPred_iff hV hR (y := ⟨y₀, hy₁⟩) (z := ⟨z₁, hz₁d⟩)).mp hpair₂
      exact hp₁_eq.trans hp₂_eq.symm
    let fV := FODefOn.imageSet hV hPch_def ![R] cx hPch_uniq
    let fM := realizeClassSet hV hR fV
    refine ⟨fM, fun p hpf ↦ ?_, fun y hyx ↦ ?_, fun y z₁ z₂ p₁ p₂ hp₁ hp₂ h1 h2 ↦ ?_⟩
    · rw [classDom_setMem_iff, mem_realizeClassSet_iff] at hpf
      dsimp only [fV] at hpf
      rw [FODefOn.setMem_imageSet_iff] at hpf
      obtain ⟨y₀, hy₀, hy₀d, -, z₀, hz₀d, hz₀m, -, hpair⟩ := hpf
      have hyM_mem : @setMem (classDom V dom) _ ⟨y₀, hy₀d⟩ x :=
        classDom_setMem_iff.mpr ((setMem_classChildren_iff hV hR).mp hy₀).2
      have hp_eq : p = riegerPairM hV hR ⟨y₀, hy₀d⟩ ⟨z₀, hz₀d⟩ :=
        Subtype.ext ((eqValRiegerPairPred_iff hV hR (y := ⟨y₀, hy₀d⟩) (z := ⟨z₀, hz₀d⟩)).mp hpair)
      exact ⟨⟨y₀, hy₀d⟩, hyM_mem, ⟨z₀, hz₀d⟩, classDom_setMem_iff.mpr hz₀m,
        (isKuratowskiPair_riegerPairM_iff hV hR).mpr hp_eq⟩
    · have hy_cx : y.val ∈ₛ cx :=
        (val_setMem_classChildren_iff hV hR).mpr (classDom_setMem_iff.mp hyx)
      let cy := classChildren hV hR y
      have hcy_sub : ∀ w : V, w ∈ₛ cy → w ∈ₛ U := fun w hw ↦
        (setMem_sUnionSet_iff hV).mpr ⟨cy,
          (setMem_childrenFamilySet_iff hV hR).mpr ⟨y, hyx, rfl⟩, hw⟩
      obtain ⟨z_wit, hz_wit⟩ := hx y hyx
      have hcy_ne : ∃ w : V, w ∈ₛ cy :=
        ⟨z_wit.val, (val_setMem_classChildren_iff hV hR).mpr (classDom_setMem_iff.mp hz_wit)⟩
      obtain ⟨z₀, hz₀_cy, hz₀_min⟩ := hmin cy hcy_sub hcy_ne
      obtain ⟨hz₀d, hz₀m⟩ := (setMem_classChildren_iff hV hR).mp hz₀_cy
      let zM : classDom V dom := ⟨z₀, hz₀d⟩
      let pM := riegerPairM hV hR y zM
      have hkp : IsKuratowskiPair pM y zM :=
        (isKuratowskiPair_riegerPairM_iff hV hR).mpr rfl
      refine ⟨zM, classDom_setMem_iff.mpr hz₀m, pM, ?_, hkp⟩
      rw [classDom_setMem_iff, mem_realizeClassSet_iff]
      dsimp only [fV]
      rw [FODefOn.setMem_imageSet_iff]
      refine ⟨y.val, hy_cx, y.property, pM.property, z₀, hz₀d, hz₀m, fun w hwd hwm ↦ ?_, ?_⟩
      · exact hz₀_min w ((setMem_classChildren_iff hV hR).mpr ⟨hwd, hwm⟩)
      · exact (eqValRiegerPairPred_iff hV hR (y := y) (z := zM)).mpr rfl
    · rw [classDom_setMem_iff, mem_realizeClassSet_iff] at hp₁ hp₂
      dsimp only [fV] at hp₁ hp₂
      rw [FODefOn.setMem_imageSet_iff] at hp₁ hp₂
      obtain ⟨y₁, hy₁_cx, hy₁d, -, w₁, hw₁d, hw₁m, hw₁min, hpair₁⟩ := hp₁
      obtain ⟨y₂, -, hy₂d, -, w₂, hw₂d, hw₂m, hw₂min, hpair₂⟩ := hp₂
      have hkp₁' : IsKuratowskiPair p₁ ⟨y₁, hy₁d⟩ ⟨w₁, hw₁d⟩ :=
        (isKuratowskiPair_riegerPairM_iff hV hR).mpr (Subtype.ext
          ((eqValRiegerPairPred_iff hV hR (y := ⟨y₁, hy₁d⟩) (z := ⟨w₁, hw₁d⟩)).mp hpair₁))
      have hkp₂' : IsKuratowskiPair p₂ ⟨y₂, hy₂d⟩ ⟨w₂, hw₂d⟩ :=
        (isKuratowskiPair_riegerPairM_iff hV hR).mpr (Subtype.ext
          ((eqValRiegerPairPred_iff hV hR (y := ⟨y₂, hy₂d⟩) (z := ⟨w₂, hw₂d⟩)).mp hpair₂))
      have hpair_inj : ∀ {a₁ b₁ a₂ b₂ q : classDom V dom},
          IsKuratowskiPair q a₁ b₁ → IsKuratowskiPair q a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
        intro a₁ b₁ a₂ b₂ q hq₁ hq₂
        have heq_p : riegerPairM hV hR a₁ b₁ = riegerPairM hV hR a₂ b₂ :=
          ((isKuratowskiPair_riegerPairM_iff hV hR).mp hq₁).symm.trans
            ((isKuratowskiPair_riegerPairM_iff hV hR).mp hq₂)
        let s₁ := realizeClassSet hV hR (singletonSet hV a₁.val)
        let t₁ := realizeClassSet hV hR (pairSet hV a₁.val b₁.val)
        let s₂ := realizeClassSet hV hR (singletonSet hV a₂.val)
        let t₂ := realizeClassSet hV hR (pairSet hV a₂.val b₂.val)
        have hcs₁ : classChildren hV hR s₁ = singletonSet hV a₁.val :=
          classChildren_realizeClassSet hV hR fun w hw ↦
            ((setMem_singletonSet_iff hV).mp hw).symm ▸ a₁.property
        have hct₁ : classChildren hV hR t₁ = pairSet hV a₁.val b₁.val :=
          classChildren_realizeClassSet hV hR fun w hw ↦
            ((setMem_pairSet_iff hV).mp hw).elim (fun h ↦ h.symm ▸ a₁.property)
                (fun h ↦ h.symm ▸ b₁.property)
        have hcs₂ : classChildren hV hR s₂ = singletonSet hV a₂.val :=
          classChildren_realizeClassSet hV hR fun w hw ↦
            ((setMem_singletonSet_iff hV).mp hw).symm ▸ a₂.property
        have hct₂ : classChildren hV hR t₂ = pairSet hV a₂.val b₂.val :=
          classChildren_realizeClassSet hV hR fun w hw ↦
            ((setMem_pairSet_iff hV).mp hw).elim (fun h ↦ h.symm ▸ a₂.property)
                (fun h ↦ h.symm ▸ b₂.property)
        have hcp : pairSet hV s₁.val t₁.val = pairSet hV s₂.val t₂.val := by
          have hc := congrArg (classChildren hV hR) heq_p
          dsimp only [riegerPairM] at hc
          rwa [classChildren_realizeClassSet hV hR (fun w hw ↦
              ((setMem_pairSet_iff hV).mp hw).elim (fun h ↦ h.symm ▸ s₁.property)
                  (fun h ↦ h.symm ▸ t₁.property)),
            classChildren_realizeClassSet hV hR (fun w hw ↦
              ((setMem_pairSet_iff hV).mp hw).elim (fun h ↦ h.symm ▸ s₂.property)
                  (fun h ↦ h.symm ▸ t₂.property))]
            at hc
        have hkpV : kuratowskiPair hV a₁.val b₁.val = kuratowskiPair hV a₂.val b₂.val := by
          refine ext_of_model hV fun w ↦ ?_
          change w ∈ₛ pairSet hV (singletonSet hV a₁.val) (pairSet hV a₁.val b₁.val) ↔
            w ∈ₛ pairSet hV (singletonSet hV a₂.val) (pairSet hV a₂.val b₂.val)
          rw [← hcs₁, ← hct₁, ← hcs₂, ← hct₂, setMem_pairSet_iff, setMem_pairSet_iff]
          constructor
          · rintro (rfl | rfl)
            · have hm : s₁.val ∈ₛ pairSet hV s₂.val t₂.val :=
                hcp ▸ (setMem_pairSet_iff hV).mpr (Or.inl rfl)
              exact ((setMem_pairSet_iff hV).mp hm).imp
                (fun h ↦ congrArg (classChildren hV hR) (Subtype.ext h))
                (fun h ↦ congrArg (classChildren hV hR) (Subtype.ext h))
            · have hm : t₁.val ∈ₛ pairSet hV s₂.val t₂.val :=
                hcp ▸ (setMem_pairSet_iff hV).mpr (Or.inr rfl)
              exact ((setMem_pairSet_iff hV).mp hm).imp
                (fun h ↦ congrArg (classChildren hV hR) (Subtype.ext h))
                (fun h ↦ congrArg (classChildren hV hR) (Subtype.ext h))
          · rintro (rfl | rfl)
            · have hm : s₂.val ∈ₛ pairSet hV s₁.val t₁.val :=
                hcp.symm ▸ (setMem_pairSet_iff hV).mpr (Or.inl rfl)
              exact ((setMem_pairSet_iff hV).mp hm).imp
                (fun h ↦ congrArg (classChildren hV hR) (Subtype.ext h))
                (fun h ↦ congrArg (classChildren hV hR) (Subtype.ext h))
            · have hm : t₂.val ∈ₛ pairSet hV s₁.val t₁.val :=
                hcp.symm ▸ (setMem_pairSet_iff hV).mpr (Or.inr rfl)
              exact ((setMem_pairSet_iff hV).mp hm).imp
                (fun h ↦ congrArg (classChildren hV hR) (Subtype.ext h))
                (fun h ↦ congrArg (classChildren hV hR) (Subtype.ext h))
        obtain ⟨ha, hb⟩ := (kuratowskiPair_inj hV).mp hkpV
        exact ⟨Subtype.ext ha, Subtype.ext hb⟩
      obtain ⟨hy₁_eq, -⟩ := hpair_inj h1 hkp₁'
      obtain ⟨hy₂_eq, -⟩ := hpair_inj h2 hkp₂'
      have hy₁₂ : y₁ = y₂ :=
        (congrArg Subtype.val hy₁_eq).symm.trans (congrArg Subtype.val hy₂_eq)
      subst hy₁₂
      have hp_eq : p₁.val = p₂.val := hPch_uniq y₁ hy₁_cx p₁.val p₂.val
        ⟨hy₁d, p₁.property, w₁, hw₁d, hw₁m, hw₁min, hpair₁⟩
        ⟨hy₂d, p₂.property, w₂, hw₂d, hw₂m, hw₂min, hpair₂⟩
      have hp_eq' : p₁ = p₂ := Subtype.ext hp_eq
      subst hp_eq'
      exact (hpair_inj h1 h2).2
  · -- 8. Separation schema
    intro n φ ps a
    let φRel := BoundedFormula.relativizeSet dom mem φ
    let psa : Fin (n + 1) → classDom V dom := Fin.snoc ps a
    let bV := FODefOn.sepSet hV (FODefOn.of_formula φRel) (Subtype.val ∘ psa)
      (classChildren hV hR a)
    refine ⟨realizeClassSet hV hR bV, fun z ↦ ?_⟩
    rw [classDom_setMem_iff, mem_realizeClassSet_iff]
    dsimp only [bV]
    rw [FODefOn.setMem_sepSet_iff, val_setMem_classChildren_iff, ← classDom_setMem_iff]
    have hcomp : Fin.snoc (Subtype.val ∘ psa) z.val = Subtype.val ∘ Fin.snoc psa z :=
      (Fin.comp_snoc Subtype.val psa z).symm
    rw [hcomp, BoundedFormula.realize_relativizeSet]
  · -- 9. Replacement schema
    intro n ψ ps a huniq
    let ψRel := BoundedFormula.relativizeSet dom mem ψ
    let Prep : (Fin (n + 2) → V) → Prop := fun xs ↦
      dom.Realize Empty.elim ![xs (Fin.last n).castSucc] ∧
        dom.Realize Empty.elim ![xs (Fin.last (n + 1))] ∧
        ψRel.Realize Empty.elim xs
    have hPrep_def : FODefOn V Prep :=
      (foDefOn_dom dom (Fin.last n).castSucc).and
        ((foDefOn_dom dom (Fin.last (n + 1))).and (FODefOn.of_formula ψRel))
    have hPrep_uniq : ∀ x₀ : V, x₀ ∈ₛ classChildren hV hR a → ∀ y₁ y₂ : V,
        Prep (Fin.snoc (Fin.snoc (Subtype.val ∘ ps) x₀) y₁) →
        Prep (Fin.snoc (Fin.snoc (Subtype.val ∘ ps) x₀) y₂) → y₁ = y₂ := by
      intro x₀ hx₀ y₁ y₂ hy₁ hy₂
      simp only [Prep, Fin.snoc_last, Fin.snoc_castSucc] at hy₁ hy₂
      obtain ⟨hx₀d, hy₁d, hψ₁⟩ := hy₁
      obtain ⟨-, hy₂d, hψ₂⟩ := hy₂
      have hxM : @setMem (classDom V dom) _ ⟨x₀, hx₀d⟩ a :=
        classDom_setMem_iff.mpr ((setMem_classChildren_iff hV hR).mp hx₀).2
      have hsnoc₁ : Fin.snoc (Fin.snoc (Subtype.val ∘ ps) x₀) y₁ =
          Subtype.val ∘ Fin.snoc (Fin.snoc ps ⟨x₀, hx₀d⟩) ⟨y₁, hy₁d⟩ := by
        funext i
        refine Fin.lastCases (by simp) (fun j ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j) i
      have hsnoc₂ : Fin.snoc (Fin.snoc (Subtype.val ∘ ps) x₀) y₂ =
          Subtype.val ∘ Fin.snoc (Fin.snoc ps ⟨x₀, hx₀d⟩) ⟨y₂, hy₂d⟩ := by
        funext i
        refine Fin.lastCases (by simp) (fun j ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j) i
      rw [hsnoc₁, BoundedFormula.realize_relativizeSet] at hψ₁
      rw [hsnoc₂, BoundedFormula.realize_relativizeSet] at hψ₂
      exact congrArg Subtype.val (huniq ⟨x₀, hx₀d⟩ hxM ⟨y₁, hy₁d⟩ ⟨y₂, hy₂d⟩ hψ₁ hψ₂)
    let bV := FODefOn.imageSet hV hPrep_def (Subtype.val ∘ ps) (classChildren hV hR a) hPrep_uniq
    refine ⟨realizeClassSet hV hR bV, fun y ↦ ?_⟩
    rw [classDom_setMem_iff, mem_realizeClassSet_iff]
    dsimp only [bV]
    rw [FODefOn.setMem_imageSet_iff]
    constructor
    · rintro ⟨x₀, hx₀, hPrep⟩
      simp only [Prep, Fin.snoc_last, Fin.snoc_castSucc] at hPrep
      obtain ⟨hx₀d, _, hψ⟩ := hPrep
      have hxM : @setMem (classDom V dom) _ ⟨x₀, hx₀d⟩ a :=
        classDom_setMem_iff.mpr ((setMem_classChildren_iff hV hR).mp hx₀).2
      have hsnoc : Fin.snoc (Fin.snoc (Subtype.val ∘ ps) x₀) y.val =
          Subtype.val ∘ Fin.snoc (Fin.snoc ps ⟨x₀, hx₀d⟩) y := by
        funext i
        refine Fin.lastCases (by simp) (fun j ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j) i
      rw [hsnoc, BoundedFormula.realize_relativizeSet] at hψ
      exact ⟨⟨x₀, hx₀d⟩, hxM, hψ⟩
    · rintro ⟨x, hxa, hψ⟩
      refine ⟨x.val, (val_setMem_classChildren_iff hV hR).mpr (classDom_setMem_iff.mp hxa), ?_⟩
      simp only [Prep, Fin.snoc_last, Fin.snoc_castSucc]
      refine ⟨x.property, y.property, ?_⟩
      have hsnoc : Fin.snoc (Fin.snoc (Subtype.val ∘ ps) x.val) y.val =
          Subtype.val ∘ Fin.snoc (Fin.snoc ps x) y := by
        funext i
        refine Fin.lastCases (by simp) (fun j ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j) i
      rw [hsnoc, BoundedFormula.realize_relativizeSet]
      exact hψ

/-! ### 2. Internal set operations and $\omega$-standardness of Rieger class models -/

theorem emptySet_classModel (hR : IsRiegerClass V dom mem) :
    @emptySet (classDom V dom) (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) =
      realizeClassSet hV hR (emptySet hV) := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  refine ext_of_model hM fun z ↦ ⟨fun hz ↦ (not_setMem_emptySet hM z hz).elim, fun hz ↦ ?_⟩
  rw [classDom_setMem_iff, mem_realizeClassSet_iff] at hz
  exact (not_setMem_emptySet hV z.val hz).elim

theorem pairSet_classModel (hR : IsRiegerClass V dom mem) (x y : classDom V dom) :
    @pairSet (classDom V dom) (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x y =
      realizeClassSet hV hR (pairSet hV x.val y.val) := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  refine ext_of_model hM fun z ↦ ?_
  rw [setMem_pairSet_iff hM, classDom_setMem_iff, mem_realizeClassSet_iff, setMem_pairSet_iff hV,
    Subtype.ext_iff, Subtype.ext_iff]

theorem singletonSet_classModel (hR : IsRiegerClass V dom mem) (x : classDom V dom) :
    @singletonSet (classDom V dom) (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x =
      realizeClassSet hV hR (singletonSet hV x.val) :=
  pairSet_classModel hV hR x x

theorem succSet_classModel (hR : IsRiegerClass V dom mem) (x : classDom V dom) :
    @succSet (classDom V dom) (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x =
      realizeClassSet hV hR (insertSet hV x.val (classChildren hV hR x)) := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  refine ext_of_model hM fun z ↦ ?_
  rw [setMem_succSet_iff hM, classDom_setMem_iff, classDom_setMem_iff, mem_realizeClassSet_iff,
    setMem_insertSet_iff hV, val_setMem_classChildren_iff, Subtype.ext_iff, or_comm]

theorem unionSet_classModel (hR : IsRiegerClass V dom mem) (x y : classDom V dom) :
    @unionSet (classDom V dom) (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x y =
      realizeClassSet hV hR (unionSet hV (classChildren hV hR x) (classChildren hV hR y)) := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  refine ext_of_model hM fun z ↦ ?_
  rw [setMem_unionSet_iff hM, classDom_setMem_iff, classDom_setMem_iff, classDom_setMem_iff,
    mem_realizeClassSet_iff, setMem_unionSet_iff hV, val_setMem_classChildren_iff,
    val_setMem_classChildren_iff]

private noncomputable def riegerOmegaMap (hR : IsRiegerClass V dom mem)
    (n : {n : V // n ∈ₛ omegaSet hV}) : classDom V dom :=
  ⟨fnApp hV (riegerOmegaFn hV hR) n.val, riegerOmegaFn_dom hV hR n.property⟩

private lemma riegerOmegaMap_zero (hR : IsRiegerClass V dom mem) :
    riegerOmegaMap hV hR ⟨emptySet hV, emptySet_mem_omegaSet hV⟩ =
      @emptySet (classDom V dom) (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) := by
  rw [emptySet_classModel hV hR]
  exact Subtype.ext (riegerOmegaFn_spec hV hR).2.2.2.1

private lemma riegerOmegaMap_succ (hR : IsRiegerClass V dom mem)
    (n : {n : V // n ∈ₛ omegaSet hV}) :
    riegerOmegaMap hV hR ⟨succSet hV n.val, succSet_mem_omegaSet hV n.property⟩ =
      @succSet (classDom V dom) (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV)
        (riegerOmegaMap hV hR n) := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  have hst := (riegerOmegaFn_spec hV hR).2.2.2.2 n.val n.property
  rcases hst with ⟨-, -, hw⟩ | ⟨hnot, -⟩
  · refine ext_of_model hM fun z ↦ ?_
    rw [setMem_succSet_iff hM, classDom_setMem_iff, classDom_setMem_iff, Subtype.ext_iff]
    exact hw z.val z.property
  · exact (hnot (riegerOmegaMap hV hR n).property).elim

private lemma riegerOmegaMap_mem_omegaSet (hR : IsRiegerClass V dom mem)
    (n : {n : V // n ∈ₛ omegaSet hV}) :
    @setMem (classDom V dom) (classSetStructure V dom mem) (riegerOmegaMap hV hR n)
      (@omegaSet (classDom V dom) (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV)) := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  let f := riegerOmegaFn hV hR
  have hsp := riegerOmegaFn_spec hV hR
  let C := classChildren hV hR (@omegaSet (classDom V dom) _ hM)
  let Q : V → V → Prop := fun p₀ k ↦
    ∃ f₀ c₀ y : V, p₀ = kuratowskiPair hV f₀ c₀ ∧ kuratowskiPair hV k y ∈ₛ f₀ ∧ y ∈ₛ c₀
  have hQ_def : FODefOn V (fun xs : Fin 2 → V ↦ Q (xs 0) (xs 1)) :=
    FODefOn.congr (fun _ ↦ Iff.rfl)
      (FODefOn.ex (FODefOn.ex (FODefOn.ex
        ((FODefOn.eq_kuratowskiPair hV 0 2 3).and
          ((FODefOn.mem_kuratowskiPair hV 2 1 4).and (FODefOn.of_mem 4 3))))))
  let pParam := kuratowskiPair hV f C
  have h0 : Q pParam (emptySet hV) := by
    refine ⟨f, C, (riegerOmegaMap hV hR ⟨emptySet hV, emptySet_mem_omegaSet hV⟩).val, rfl,
      riegerOmegaFn_app_mem hV hR (emptySet_mem_omegaSet hV), ?_⟩
    dsimp only [C]
    rw [val_setMem_classChildren_iff, ← classDom_setMem_iff, riegerOmegaMap_zero hV hR]
    exact emptySet_mem_omegaSet hM
  have hstep : ∀ k : V, k ∈ₛ omegaSet hV → Q pParam k → Q pParam (succSet hV k) := by
    intro k hk ⟨f₀, c₀, y, hp, hky, hyc⟩
    obtain ⟨hf_eq, hc_eq⟩ := (kuratowskiPair_inj hV).mp hp
    subst hf_eq; subst hc_eq
    have hy_eq : fnApp hV f k = y := fnApp_eq_of_mem hV hsp.1 hky
    have hkM : @setMem (classDom V dom) _ (riegerOmegaMap hV hR ⟨k, hk⟩) (omegaSet hM) := by
      rw [classDom_setMem_iff, ← val_setMem_classChildren_iff hV hR]
      dsimp only [riegerOmegaMap]
      rwa [hy_eq]
    refine ⟨f, C, (riegerOmegaMap hV hR ⟨succSet hV k, succSet_mem_omegaSet hV hk⟩).val, rfl,
      riegerOmegaFn_app_mem hV hR (succSet_mem_omegaSet hV hk), ?_⟩
    dsimp only [C]
    rw [val_setMem_classChildren_iff, ← classDom_setMem_iff, riegerOmegaMap_succ hV hR ⟨k, hk⟩]
    exact succSet_mem_omegaSet hM hkM
  obtain ⟨f₀, c₀, y, hp, hny, hyc⟩ :=
    omegaSet_induction₁ hV Q hQ_def pParam h0 hstep n.val n.property
  obtain ⟨hf_eq, hc_eq⟩ := (kuratowskiPair_inj hV).mp hp
  subst hf_eq; subst hc_eq
  have hy_eq : fnApp hV f n.val = y := fnApp_eq_of_mem hV hsp.1 hny
  rw [classDom_setMem_iff, ← val_setMem_classChildren_iff hV hR]
  dsimp only [riegerOmegaMap]
  rwa [hy_eq]

private lemma riegerOmegaMap_surj (hR : IsRiegerClass V dom mem)
    (m : classDom V dom)
    (hm : @setMem (classDom V dom) (classSetStructure V dom mem) m
      (@omegaSet (classDom V dom) (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV))) :
    ∃ n : {n : V // n ∈ₛ omegaSet hV}, riegerOmegaMap hV hR n = m := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  have hsp := riegerOmegaFn_spec hV hR
  let IM := realizeClassSet hV hR (riegerOmegaRangeSet hV hR)
  have hIM_ind : IsInductiveSet hM IM := by
    rw [isInductiveSet_iff hM]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [← riegerOmegaMap_zero hV hR, classDom_setMem_iff, mem_realizeClassSet_iff,
        setMem_riegerOmegaRangeSet_iff]
      exact ⟨emptySet hV, emptySet_mem_omegaSet hV,
        riegerOmegaFn_app_mem hV hR (emptySet_mem_omegaSet hV)⟩
    · rw [classDom_setMem_iff, mem_realizeClassSet_iff, setMem_riegerOmegaRangeSet_iff] at hx
      obtain ⟨k, hk, hkx⟩ := hx
      have hx_eq : x = riegerOmegaMap hV hR ⟨k, hk⟩ :=
        Subtype.ext (fnApp_eq_of_mem hV hsp.1 hkx).symm
      rw [hx_eq, ← riegerOmegaMap_succ hV hR ⟨k, hk⟩, classDom_setMem_iff, mem_realizeClassSet_iff,
        setMem_riegerOmegaRangeSet_iff]
      exact ⟨succSet hV k, succSet_mem_omegaSet hV hk,
        riegerOmegaFn_app_mem hV hR (succSet_mem_omegaSet hV hk)⟩
  have hm_IM : m ∈ₛ IM := omegaSet_subset_of_isInductiveSet hM hIM_ind m hm
  rw [classDom_setMem_iff, mem_realizeClassSet_iff, setMem_riegerOmegaRangeSet_iff] at hm_IM
  obtain ⟨k, hk, hkm⟩ := hm_IM
  exact ⟨⟨k, hk⟩, Subtype.ext (fnApp_eq_of_mem hV hsp.1 hkm)⟩

private lemma riegerOmegaMap_mono (hR : IsRiegerClass V dom mem)
    (k n : {n : V // n ∈ₛ omegaSet hV}) (hkn : k.val ∈ₛ n.val) :
    @setMem (classDom V dom) (classSetStructure V dom mem)
      (riegerOmegaMap hV hR k) (riegerOmegaMap hV hR n) := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  let f := riegerOmegaFn hV hR
  have hsp := riegerOmegaFn_spec hV hR
  let Q : V → V → V → Prop := fun f₀ k₀ m₀ ↦
    k₀ ∈ₛ m₀ → ∃ yk ym : V,
      kuratowskiPair hV k₀ yk ∈ₛ f₀ ∧ kuratowskiPair hV m₀ ym ∈ₛ f₀ ∧
        mem.Realize Empty.elim ![yk, ym]
  have hQ_def : FODefOn V (fun xs : Fin 3 → V ↦ Q (xs 0) (xs 1) (xs 2)) :=
    FODefOn.congr (fun _ ↦ Iff.rfl)
      ((FODefOn.of_mem 1 2).imp
        (FODefOn.ex (FODefOn.ex
          ((FODefOn.mem_kuratowskiPair hV 0 1 3).and
            ((FODefOn.mem_kuratowskiPair hV 0 2 4).and (foDefOn_mem mem 3 4))))))
  have h0 : Q f k.val (emptySet hV) := fun hk0 ↦ (not_setMem_emptySet hV k.val hk0).elim
  have hstep : ∀ m₀ : V, m₀ ∈ₛ omegaSet hV → Q f k.val m₀ → Q f k.val (succSet hV m₀) := by
    intro m₀ hm₀ ih hkms
    refine ⟨(riegerOmegaMap hV hR k).val,
      (riegerOmegaMap hV hR ⟨succSet hV m₀, succSet_mem_omegaSet hV hm₀⟩).val,
      riegerOmegaFn_app_mem hV hR k.property,
      riegerOmegaFn_app_mem hV hR (succSet_mem_omegaSet hV hm₀), ?_⟩
    rw [← classDom_setMem_iff, riegerOmegaMap_succ hV hR ⟨m₀, hm₀⟩, setMem_succSet_iff hM]
    rcases (setMem_succSet_iff hV).mp hkms with hkm₀ | hkeq
    · obtain ⟨yk, ym, hkyk, hmym, hmem_y⟩ := ih hkm₀
      have hyk : yk = (riegerOmegaMap hV hR k).val := (fnApp_eq_of_mem hV hsp.1 hkyk).symm
      have hym : ym = (riegerOmegaMap hV hR ⟨m₀, hm₀⟩).val := (fnApp_eq_of_mem hV hsp.1 hmym).symm
      rw [hyk, hym] at hmem_y
      exact Or.inl (classDom_setMem_iff.mpr hmem_y)
    · exact Or.inr (congrArg (riegerOmegaMap hV hR) (Subtype.ext hkeq))
  obtain ⟨yk, ym, hkyk, hnym, hmem_y⟩ :=
    omegaSet_induction₂ hV Q hQ_def f k.val h0 hstep n.val n.property hkn
  have hyk : yk = (riegerOmegaMap hV hR k).val := (fnApp_eq_of_mem hV hsp.1 hkyk).symm
  have hym : ym = (riegerOmegaMap hV hR n).val := (fnApp_eq_of_mem hV hsp.1 hnym).symm
  rw [hyk, hym] at hmem_y
  exact classDom_setMem_iff.mpr hmem_y

private lemma riegerOmegaMap_inj (hR : IsRiegerClass V dom mem) :
    Function.Injective (riegerOmegaMap hV hR) := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  intro k n heq
  rcases mem_omegaSet_trichotomy hV k.property n.property with hkn | hkeq | hnk
  · have hm := riegerOmegaMap_mono hV hR k n hkn
    rw [heq] at hm
    exact (mem_omegaSet_notMem_self hM (riegerOmegaMap_mem_omegaSet hV hR n) hm).elim
  · exact Subtype.ext hkeq
  · have hm := riegerOmegaMap_mono hV hR n k hnk
    rw [heq] at hm
    exact (mem_omegaSet_notMem_self hM (riegerOmegaMap_mem_omegaSet hV hR n) hm).elim

/-- Canonical order- and arithmetic-preserving bijection between `omegaSet hV` in `V` and
`omegaSet` in the Rieger class model `classDom V dom`. -/
noncomputable def riegerOmegaEquiv (hR : IsRiegerClass V dom mem) :
    {n : V // n ∈ₛ omegaSet hV} ≃
      {m : classDom V dom //
        @setMem (classDom V dom) (classSetStructure V dom mem) m
          (@omegaSet (classDom V dom) (classSetStructure V dom mem)
            (hR.model_zfcMinusTheory hV))} :=
  Equiv.ofBijective
    (fun n ↦ ⟨riegerOmegaMap hV hR n, riegerOmegaMap_mem_omegaSet hV hR n⟩)
    ⟨fun ⦃a b⦄ heq ↦ @riegerOmegaMap_inj V _ hV dom mem hR a b (congrArg Subtype.val heq),
      fun ⟨m, hm⟩ ↦ let ⟨n, hn⟩ := riegerOmegaMap_surj hV hR m hm
        ⟨n, Subtype.ext hn⟩⟩

@[simp]
theorem riegerOmegaEquiv_zero (hR : IsRiegerClass V dom mem) :
    (riegerOmegaEquiv hV hR ⟨emptySet hV, emptySet_mem_omegaSet hV⟩).val =
      @emptySet (classDom V dom) (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) :=
  riegerOmegaMap_zero hV hR

@[simp]
theorem riegerOmegaEquiv_succ (hR : IsRiegerClass V dom mem)
    (n : {n : V // n ∈ₛ omegaSet hV}) :
    (riegerOmegaEquiv hV hR ⟨succSet hV n.val, succSet_mem_omegaSet hV n.property⟩).val =
      @succSet (classDom V dom) (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV)
        (riegerOmegaEquiv hV hR n).val :=
  riegerOmegaMap_succ hV hR n

theorem riegerOmegaEquiv_mem_iff (hR : IsRiegerClass V dom mem)
    (k n : {n : V // n ∈ₛ omegaSet hV}) :
    @setMem (classDom V dom) (classSetStructure V dom mem)
        (riegerOmegaEquiv hV hR k).val (riegerOmegaEquiv hV hR n).val ↔
      k.val ∈ₛ n.val := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  refine ⟨fun hmem ↦ ?_, riegerOmegaMap_mono hV hR k n⟩
  rcases mem_omegaSet_trichotomy hV k.property n.property with hkn | hkeq | hnk
  · exact hkn
  · have hkeq' : k = n := Subtype.ext hkeq
    rw [hkeq'] at hmem
    exact (mem_omegaSet_notMem_self hM (riegerOmegaEquiv hV hR n).property hmem).elim
  · have hrev := riegerOmegaMap_mono hV hR n k hnk
    have htrans := mem_omegaSet_isTransitiveSet hM (riegerOmegaEquiv hV hR n).property
    have hself := htrans.mem_trans hmem hrev
    exact (mem_omegaSet_notMem_self hM (riegerOmegaEquiv hV hR n).property hself).elim

end RiegerModel
end FirstOrder.Language
