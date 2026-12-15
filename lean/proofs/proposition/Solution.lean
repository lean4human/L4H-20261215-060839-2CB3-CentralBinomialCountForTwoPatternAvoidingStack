import Target
import Mathlib

-- Translate the target's Boolean pattern tests into relations on list positions.

def positionTriple (adjFirst adjLast : Bool) (test : ℕ → ℕ → ℕ → Bool) (word : List ℕ) : Prop :=
  ∃ a i b j c k, word[i]? = some a ∧ word[j]? = some b ∧ word[k]? = some c ∧
    i < j ∧ j < k ∧ (adjFirst = false ∨ i + 1 = j) ∧
    (adjLast = false ∨ j + 1 = k) ∧ test a b c = true

theorem triple_positions (af al : Bool) (test : ℕ → ℕ → ℕ → Bool) (word : List ℕ) :
    zhaoHasTriple af al test word = true ↔ positionTriple af al test word := by
  have hzip : word.zip (List.range word.length) = word.zipIdx := by
    rw [List.zipIdx_eq_zip_range',List.range_eq_range']
  simp only [zhaoHasTriple,hzip,List.any_eq_true,Prod.exists,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,List.mk_mem_zipIdx_iff_getElem?,positionTriple]
  have hnot (q : Bool) : (!q) = true ↔ q = false := by cases q <;> decide
  simp only [hnot]
  constructor
  · rintro ⟨a,i,ha,b,j,hb,c,k,hc,h⟩
    exact ⟨a,i,b,j,c,k,ha,hb,hc,by tauto⟩
  · rintro ⟨a,i,b,j,c,k,ha,hb,hc,h⟩
    exact ⟨a,i,ha,b,j,hb,c,k,hc,by tauto⟩

private theorem below_length_of_get_some {w : List ℕ} {i x : ℕ}
    (h : w[i]? = some x) : i < w.length := by
  exact List.getElem?_eq_some_iff.mp h |>.1

private theorem below_get_of_descending {w : List ℕ} {i j a b : ℕ}
    (hdesc : w.Pairwise (· > ·))
    (hi : w[i]? = some a) (hj : w[j]? = some b) (hij : i < j) : b < a := by
  obtain ⟨hi',ha⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj',hb⟩ := List.getElem?_eq_some_iff.mp hj
  rw [← ha,← hb]
  exact (List.pairwise_iff_getElem.mp hdesc) i j hi' hj' hij

private theorem get_last_at_append {w : List ℕ} {b : ℕ} :
    (w ++ [b])[w.length]? = some b := by simp

private theorem get_before_last_append {w : List ℕ} {b : ℕ} {i : ℕ}
    (hi : i < w.length) : (w ++ [b])[i]? = w[i]? :=
  List.getElem?_append_left hi

theorem central_descending_stack_is_valid (b : ℕ) (w : List ℕ)
    (hw : w.Pairwise (· > ·)) (hlow : ∀ x ∈ w, b < x) :
    zhaoForbiddenStack (w ++ [b]) = false := by
  have hdesc : (w ++ [b]).Pairwise (· > ·) :=
    List.pairwise_append.mpr ⟨hw,by simp,fun x hx y hy => by
      rw [List.mem_singleton.mp hy]
      exact hlow x hx⟩
  cases h : zhaoForbiddenStack (w ++ [b]) with
  | false => rfl
  | true =>
    simp only [zhaoForbiddenStack,Bool.or_eq_true,triple_positions] at h
    rcases h with h123 | h231
    · obtain ⟨a,i,c,j,d,k,ha,hc,_,hij,_,_,_,ho⟩ := h123
      have hca := below_get_of_descending hdesc ha hc hij
      simp only [zhaoOrder123,decide_eq_true_eq] at ho
      omega
    · obtain ⟨a,i,c,j,d,k,ha,hc,_,hij,_,_,_,ho⟩ := h231
      have hca := below_get_of_descending hdesc ha hc hij
      simp only [zhaoOrder231,decide_eq_true_eq] at ho
      omega

theorem central_push_ascending_input_allowed (b x : ℕ) (w : List ℕ)
    (hw : (x :: w).Pairwise (· > ·)) (hl : ∀ y ∈ x :: w, b < y) :
    zhaoPush x (w ++ [b]) = ([], (x :: w) ++ [b]) := by
  have hv := central_descending_stack_is_valid b (x :: w) hw hl
  cases w with
  | nil =>
    change zhaoPush x [b] = ([],[x,b])
    rw [zhaoPush]
    simp only [show zhaoForbiddenStack [x,b] = false from hv,Bool.false_eq_true,ite_false]
  | cons y w =>
    change zhaoPush x (y :: (w ++ [b])) = ([],x :: y :: (w ++ [b]))
    rw [zhaoPush]
    simp only [show zhaoForbiddenStack (x :: y :: (w ++ [b])) = false from hv,Bool.false_eq_true,ite_false]

theorem central_push_descending_input_pops {b x y : ℕ} {w : List ℕ}
    (hb : b < x) (hxy : x < y) :
    (zhaoPush x (y :: (w ++ [b]))).1 = y :: (zhaoPush x (w ++ [b])).1 ∧
    (zhaoPush x (y :: (w ++ [b]))).2 = (zhaoPush x (w ++ [b])).2 := by
  have htr : zhaoHasTriple true false zhaoOrder231 (x :: y :: (w ++ [b])) = true := by
    apply (triple_positions _ _ _ _).mpr
    refine ⟨x,0,y,1,b,w.length + 2,by simp,by simp,?_,by omega,by omega,Or.inr rfl,Or.inl rfl,?_⟩
    · change (w ++ [b])[w.length]? = some b
      simp
    · simp [zhaoOrder231,hb,hxy]
  have hf : zhaoForbiddenStack (x :: y :: (w ++ [b])) = true :=
    by simp [zhaoForbiddenStack,htr]
  rcases hp : zhaoPush x (w ++ [b]) with ⟨p,s⟩
  simp only [zhaoPush,hf,hp,ite_true]
  simp


def ordinaryDescendingPush (x : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([],[x])
  | y :: w =>
    if x < y then
      let result := ordinaryDescendingPush x w
      (y :: result.1,result.2)
    else ([],x :: y :: w)

theorem central_push_with_least_bottom (b x : ℕ) (w : List ℕ)
    (hbx : b < x) (hlo : ∀ y ∈ w, b < y)
    (hw : w.Pairwise (· > ·)) (hx : x ∉ w) :
    zhaoPush x (w ++ [b]) =
      ((ordinaryDescendingPush x w).1,(ordinaryDescendingPush x w).2 ++ [b]) := by
  induction w with
  | nil =>
    exact central_push_ascending_input_allowed b x [] (by simp) (by simpa)
  | cons y w ih =>
    have htail := List.pairwise_cons.mp hw
    have hxny : x ≠ y := fun he => hx (by simp [he])
    have hxw : x ∉ w := fun h => hx (List.mem_cons_of_mem _ h)
    by_cases h : x < y
    · have hp := central_push_descending_input_pops (w := w) hbx h
      have hr := ih (fun z hz => hlo z (List.mem_cons_of_mem _ hz)) htail.2 hxw
      apply Prod.ext
      · simp only [List.cons_append,ordinaryDescendingPush,ite_eq_left h,hp.1,hr]
      · simp only [List.cons_append,ordinaryDescendingPush,ite_eq_left h,hp.2,hr]
    · have hyx : y < x := by omega
      have hw' : (x :: y :: w).Pairwise (· > ·) := by
        apply List.pairwise_cons.mpr
        refine ⟨?_,hw⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hyx
        · exact lt_trans (htail.1 z hz) hyx
      have hkeep := central_push_ascending_input_allowed b x (y :: w) hw'
        (fun z hz => (List.mem_cons.mp hz).elim (fun h => h.symm ▸ hbx) (hlo z))
      simpa only [ordinaryDescendingPush,ite_eq_right h] using hkeep


def hasNonminimalRise (w : List ℕ) : Prop :=
  ∃ (i a b q : ℕ), w[i]? = some a ∧ w[i + 1]? = some b ∧
    a < b ∧ q ∈ w ∧ q < a

theorem central_forbidden_iff_rise (w : List ℕ) :
    zhaoForbiddenStack w = true ↔ hasNonminimalRise w := by
  simp only [zhaoForbiddenStack,Bool.or_eq_true,triple_positions]
  constructor
  · rintro (h | h)
    · obtain ⟨q,j,a,i,b,k,hq,ha,hb,_,_,_,he,ht⟩ := h
      have hk : i + 1 = k := he.resolve_left (by decide)
      have hlt : q < a ∧ a < b := by
        simpa [zhaoOrder123] using ht
      exact ⟨i,a,b,q,ha,hk.symm ▸ hb,hlt.2,List.mem_iff_getElem?.mpr ⟨j,hq⟩,hlt.1⟩
    · obtain ⟨a,i,b,j,q,k,ha,hb,hq,_,_,he,_,ht⟩ := h
      have hj : i + 1 = j := he.resolve_left (by decide)
      have hlt : q < a ∧ a < b := by
        simpa [zhaoOrder231] using ht
      exact ⟨i,a,b,q,ha,hj.symm ▸ hb,hlt.2,List.mem_iff_getElem?.mpr ⟨k,hq⟩,hlt.1⟩
  · rintro ⟨i,a,b,q,ha,hb,hab,hqw,hqa⟩
    obtain ⟨j,hq⟩ := List.mem_iff_getElem?.mp hqw
    have hji : j ≠ i := by
      intro he
      subst j
      rw [ha] at hq
      injection hq with heq
      omega
    have hji' : j ≠ i + 1 := by
      intro he
      subst j
      rw [hb] at hq
      injection hq with heq
      omega
    by_cases hj : j < i
    · exact Or.inl ⟨q,j,a,i,b,i+1,hq,ha,hb,hj,by omega,Or.inl rfl,Or.inr rfl,
        by simp [zhaoOrder123,hqa,hab]⟩
    · exact Or.inr ⟨a,i,b,i+1,q,j,ha,hb,hq,by omega,by omega,Or.inr rfl,Or.inl rfl,
        by simp [zhaoOrder231,hqa,hab]⟩

theorem central_prepend_criterion (x : ℕ) (w : List ℕ) :
    hasNonminimalRise (x :: w) ↔
      (∃ top, w[0]? = some top ∧ x < top ∧ ∃ q ∈ w, q < x) ∨
      (∃ i a b, w[i]? = some a ∧ w[i + 1]? = some b ∧ a < b ∧ x < a) ∨
      hasNonminimalRise w := by
  constructor
  · rintro ⟨i,a,b,q,ha,hb,hab,hq,hqa⟩
    rcases i with _ | i
    · left
      simp only [List.getElem?_cons_zero,Option.some.injEq] at ha
      subst a
      have hqw : q ∈ w := (List.mem_cons.mp hq).resolve_left (by omega)
      exact ⟨b,hb,hab,q,hqw,hqa⟩
    · simp only [List.getElem?_cons_succ] at ha hb
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact Or.inr (Or.inl ⟨i,a,b,ha,hb,hab,hqa⟩)
      · exact Or.inr (Or.inr ⟨i,a,b,q,ha,hb,hab,hq',hqa⟩)
  · rintro (⟨top,ht,hxt,q,hq,hqx⟩ | ⟨i,a,b,ha,hb,hab,hxa⟩ | ⟨i,a,b,q,ha,hb,hab,hq,hqa⟩)
    · exact ⟨0,x,top,q,rfl,ht,hxt,List.mem_cons_of_mem _ hq,hqx⟩
    · exact ⟨i+1,a,b,x,ha,hb,hab,by simp,hxa⟩
    · exact ⟨i+1,a,b,q,ha,hb,hab,List.mem_cons_of_mem _ hq,hqa⟩

-- Compare the target stack with an ordinary decreasing stack above a fixed suffix.

private theorem below_length_of_some {w : List ℕ} {i a : ℕ} (h : w[i]? = some a) :
    i < w.length := (List.getElem?_eq_some_iff.mp h).1

private theorem decreasing_of_indexed {w : List ℕ} {a c i j : ℕ}
    (hd : w.Pairwise (· > ·))
    (ha : w[i]? = some a) (hc : w[j]? = some c) (hij : i < j) : c < a := by
  obtain ⟨hi,ha⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj,hc⟩ := List.getElem?_eq_some_iff.mp hc
  rw [← ha,← hc]
  exact (List.pairwise_iff_getElem.mp hd) i j hi hj hij

private theorem no_rise_descending (w : List ℕ) (hw : w.Pairwise (· > ·)) :
    ¬ hasNonminimalRise w := by
  rintro ⟨i,a,c,_,ha,hc,hac,_,_⟩
  have h := decreasing_of_indexed hw ha hc (by omega)
  omega

private theorem boundary_is_only_rise {left right : List ℕ} {m a c i : ℕ}
    (hleft : (left ++ [m]).Pairwise (· > ·))
    (hright : right.Pairwise (· > ·))
    (ha : ((left ++ [m]) ++ right)[i]? = some a)
    (hc : ((left ++ [m]) ++ right)[i + 1]? = some c)
    (hac : a < c) : a = m := by
  let n := (left ++ [m]).length
  by_cases h₁ : i + 1 < n
  · rw [List.getElem?_append_left (show i < (left ++ [m]).length by omega)] at ha
    rw [List.getElem?_append_left h₁] at hc
    have he := decreasing_of_indexed hleft ha hc (by omega)
    omega
  by_cases h₂ : n ≤ i
  · rw [List.getElem?_append_right h₂] at ha
    rw [List.getElem?_append_right (by omega : (left ++ [m]).length ≤ i + 1)] at hc
    have he := decreasing_of_indexed hright ha hc (by omega)
    omega
  · have he : i = left.length := by simp [n] at *; omega
    have hil : i < (left ++ [m]).length := by simp [he]
    rw [List.getElem?_append_left hil,he] at ha
    simpa [eq_comm] using ha

private theorem below_last_of_descending {w : List ℕ} {m : ℕ}
    (hw : (w ++ [m]).Pairwise (· > ·)) : ∀ z ∈ w ++ [m], m ≤ z := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact ((List.pairwise_append.mp hw).2.2 z hz m (by simp)).le
  · rw [List.mem_singleton.mp hz]

private theorem active_and_tail_valid (left right : List ℕ) (m : ℕ)
    (hleft : (left ++ [m]).Pairwise (· > ·))
    (hright : right.Pairwise (· > ·)) (hgt : ∀ z ∈ right, m < z) :
    ¬ hasNonminimalRise ((left ++ [m]) ++ right) := by
  rintro ⟨i,a,c,q,ha,hc,hac,hq,hqa⟩
  have he := boundary_is_only_rise hleft hright ha hc hac
  subst a
  rcases List.mem_append.mp hq with hq | hq
  · have ht := below_last_of_descending hleft q hq
    omega
  · have ht := hgt q hq
    omega

private theorem stack_cons_bare_tail_allowed (b x : ℕ) (tail : List ℕ)
    (htail : (tail ++ [b]).Pairwise (· > ·)) (hx : x < b) :
    zhaoPush x (tail ++ [b]) = ([], x :: (tail ++ [b])) := by
  have hn := active_and_tail_valid [] (tail ++ [b]) x (by simp) htail
    (fun z hz => lt_of_lt_of_le hx (below_last_of_descending htail z hz))
  have hf : zhaoForbiddenStack (x :: (tail ++ [b])) = false := by
    cases h : zhaoForbiddenStack (x :: (tail ++ [b])) with
    | false => rfl
    | true => exact False.elim (hn ((central_forbidden_iff_rise _).mp h))
  cases tail with
  | nil =>
    simp only [List.nil_append] at hf ⊢
    simp only [zhaoPush,hf,Bool.false_eq_true,ite_false]
  | cons y tail =>
    simp only [List.cons_append,zhaoPush,hf,Bool.false_eq_true,ite_false] at *

private theorem boundary_rise_visible (a m : ℕ) (front tail : List ℕ)
    (ham : m < a) :
    ∃ i y z, ((front ++ [m]) ++ a :: tail)[i]? = some y ∧
      ((front ++ [m]) ++ a :: tail)[i + 1]? = some z ∧ y < z ∧ y = m := by
  refine ⟨front.length,m,a,?_,?_,ham,rfl⟩
  · rw [List.getElem?_append_left (by simp)]
    simp
  · rw [List.getElem?_append_right (by simp)]
    simp

private theorem last_is_low {u : List ℕ} {b : ℕ}
    (h : u.Pairwise (· > ·)) (hl : ∃ z ∈ u, z < b) :
    ∃ front m, u = front ++ [m] ∧ m < b := by
  obtain ⟨z,hz,hzb⟩ := hl
  rcases u.eq_nil_or_concat' with rfl | ⟨front,m,rfl⟩
  · simp at hz
  · exact ⟨front,m,rfl,lt_of_le_of_lt (below_last_of_descending h z hz) hzb⟩

private theorem forbidden_at_active_top (b x y : ℕ) (w tail : List ℕ)
    (hw : (y :: w).Pairwise (· > ·)) (htail : (tail ++ [b]).Pairwise (· > ·))
    (hlo : ∃ z ∈ y :: w, z < b) (hx : x ∉ y :: w) :
    zhaoForbiddenStack (x :: ((y :: w) ++ (tail ++ [b]))) = true ↔ x < y := by
  obtain ⟨front,m,he,hmb⟩ := last_is_low hw hlo
  let base := tail ++ [b]
  have hbd : base.Pairwise (· > ·) := htail
  have hgt : ∀ z ∈ base, m < z := fun z hz =>
    lt_of_lt_of_le hmb (below_last_of_descending htail z hz)
  have hsort : (front ++ [m]).Pairwise (· > ·) := he ▸ hw
  have hvalid : ¬ hasNonminimalRise ((y :: w) ++ base) := by
    rw [he]
    exact active_and_tail_valid front base m hsort hbd hgt
  have hm : m ∈ y :: w := he.symm ▸ by simp
  have hxm : x ≠ m := fun hh => hx (hh.symm ▸ hm)
  rw [central_forbidden_iff_rise,central_prepend_criterion]
  constructor
  · rintro (⟨top,ht,hxy,_,_,_⟩ | ⟨i,a,c,ha,hc,hac,hxa⟩ | hbad)
    · have heq : y = top := Option.some.inj ht
      simpa [← heq] using hxy
    · rw [he] at ha hc
      have ham := boundary_is_only_rise hsort hbd ha hc hac
      have hmy := below_last_of_descending hsort y (he ▸ by simp)
      omega
    · exact False.elim (hvalid hbad)
  · intro hxy
    rcases lt_or_gt_of_ne hxm with h | h
    · right
      left
      cases hb : base with
      | nil => simp [base] at hb
      | cons a s =>
        have ham := hgt a (hb.symm ▸ by simp)
        obtain ⟨i,u,v,hu,hv,huv,hum⟩ := boundary_rise_visible a m front s ham
        refine ⟨i,u,v,?_,?_,huv,by omega⟩
        · rw [he]
          change ((front ++ [m]) ++ base)[i]? = some u
          rwa [hb]
        · rw [he]
          change ((front ++ [m]) ++ base)[i+1]? = some v
          rwa [hb]
    · exact Or.inl ⟨y,rfl,hxy,m,List.mem_append_left _ hm,h⟩

theorem central_push_above_fixed_tail (b x : ℕ) (active tail : List ℕ)
    (ha : active.Pairwise (· > ·)) (ht : (tail ++ [b]).Pairwise (· > ·))
    (hlo : active ≠ [] → ∃ z ∈ active, z < b)
    (hxlow : active = [] → x < b)
    (hx : x ∉ active) :
    zhaoPush x (active ++ (tail ++ [b])) =
      ((ordinaryDescendingPush x active).1,(ordinaryDescendingPush x active).2 ++ (tail ++ [b])) := by
  induction active with
  | nil => exact stack_cons_bare_tail_allowed b x tail ht (hxlow rfl)
  | cons y active ih =>
    have hf := forbidden_at_active_top b x y active tail ha ht (hlo (by simp)) hx
    by_cases hp : x < y
    · have hnew (hn : active ≠ []) : ∃ z ∈ active, z < b := by
        obtain ⟨z,hz,hzb⟩ := hlo (by simp)
        rcases List.mem_cons.mp hz with rfl | hm
        · obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ hn
          exact ⟨u,hu,lt_trans ((List.pairwise_cons.mp ha).1 u hu) hzb⟩
        · exact ⟨z,hm,hzb⟩
      have hbase (he : active = []) : x < b := by
        obtain ⟨z,hz,hzlt⟩ := hlo (by simp)
        have hz : z = y := by simpa [he] using hz
        omega
      have hr := ih (List.pairwise_cons.mp ha).2 hnew hbase
        (fun h => hx (List.mem_cons_of_mem _ h))
      have hf' : zhaoForbiddenStack (x :: y :: (active ++ (tail ++ [b]))) = true := hf.mpr hp
      rw [List.cons_append,zhaoPush,ordinaryDescendingPush,ite_eq_left hp,hf',hr]
      rfl
    · have hf' : zhaoForbiddenStack (x :: ((y :: active) ++ (tail ++ [b]))) = false := by
        cases hc : zhaoForbiddenStack (x :: ((y :: active) ++ (tail ++ [b]))) with
        | false => rfl
        | true => exact False.elim (hp (hf.mp hc))
      change zhaoPush x (y :: (active ++ (tail ++ [b]))) = _
      rw [zhaoPush,ordinaryDescendingPush,ite_eq_right hp]
      simp only [show zhaoForbiddenStack (x :: y :: (active ++ (tail ++ [b]))) = false from hf',
        Bool.false_eq_true,ite_false]
      rfl

-- Identify the two ordinary stack traces at the first letter below the starting letter.

def ordinaryTrace : List ℕ → List ℕ → List ℕ × List ℕ
  | [], stack => ([],stack)
  | x :: input, stack =>
    let step := ordinaryDescendingPush x stack
    let rest := ordinaryTrace input step.2
    (step.1 ++ rest.1,rest.2)

def ordinaryOutput (input stack : List ℕ) : List ℕ :=
  (ordinaryTrace input stack).1 ++ (ordinaryTrace input stack).2

theorem ordinary_output_cons (x : ℕ) (input stack : List ℕ) :
    ordinaryOutput (x :: input) stack =
      (ordinaryDescendingPush x stack).1 ++ ordinaryOutput input (ordinaryDescendingPush x stack).2 := by
  simp [ordinaryOutput,ordinaryTrace,List.append_assoc]

theorem ordinary_push_splits (x : ℕ) (w : List ℕ) :
    ∃ saved, w = (ordinaryDescendingPush x w).1 ++ saved ∧
      (ordinaryDescendingPush x w).2 = x :: saved := by
  induction w with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons y w ih =>
    by_cases h : x < y
    · obtain ⟨s,hp,hs⟩ := ih
      simp only [ordinaryDescendingPush,ite_eq_left h]
      exact ⟨s,congrArg (List.cons y) hp,hs⟩
    · simp only [ordinaryDescendingPush,ite_eq_right h]
      exact ⟨y :: w,rfl,rfl⟩

theorem ordinary_push_perm (x : ℕ) (w : List ℕ) :
    (x :: w).Perm ((ordinaryDescendingPush x w).1 ++ (ordinaryDescendingPush x w).2) := by
  obtain ⟨saved,hp,hs⟩ := ordinary_push_splits x w
  rw [hs]
  exact List.perm_cons_append_cons x (hp ▸ .refl _)

theorem ordinary_push_decreasing (x : ℕ) (w : List ℕ)
    (hw : w.Pairwise (· > ·)) (hx : x ∉ w) :
    (ordinaryDescendingPush x w).2.Pairwise (· > ·) := by
  induction w with
  | nil => simp [ordinaryDescendingPush]
  | cons y w ih =>
    have ⟨hy,hw'⟩ := List.pairwise_cons.mp hw
    by_cases hc : x < y
    · simpa only [ordinaryDescendingPush,ite_eq_left hc] using
        ih hw' (fun hh => hx (List.mem_cons_of_mem _ hh))
    · simp only [ordinaryDescendingPush,ite_eq_right hc,List.pairwise_cons]
      have hxy : x ≠ y := fun he => hx (by simp [he])
      have hyx : y < x := by omega
      exact ⟨fun z hz => (List.mem_cons.mp hz).elim (fun he => he.symm ▸ hyx)
          (fun hz => lt_trans (hy z hz) hyx),hy,hw'⟩

theorem ordinary_push_keeps_low (b x : ℕ) (w : List ℕ)
    (hlow : ∃ z ∈ x :: w, z < b) :
    ∃ z ∈ (ordinaryDescendingPush x w).2, z < b := by
  induction w with
  | nil => exact hlow
  | cons y w ih =>
    by_cases h : x < y
    · simp only [ordinaryDescendingPush,ite_eq_left h]
      apply ih
      obtain ⟨z,hz,hzb⟩ := hlow
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨z,by simp,hzb⟩
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨x,by simp,lt_trans h hzb⟩
        · exact ⟨z,List.mem_cons_of_mem _ hz,hzb⟩
    · simpa only [ordinaryDescendingPush,ite_eq_right h]

theorem ordinary_transition_perm (x : ℕ) (input stack : List ℕ) :
    ((x :: input) ++ stack).Perm
      ((ordinaryDescendingPush x stack).1 ++ (input ++ (ordinaryDescendingPush x stack).2)) := by
  let p := (ordinaryDescendingPush x stack).1
  let s := (ordinaryDescendingPush x stack).2
  have hmove : ((x :: input) ++ stack).Perm (input ++ x :: stack) :=
    List.perm_cons_append_cons x (.refl _)
  have hswap : (input ++ (p ++ s)).Perm (p ++ (input ++ s)) := by
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := input) (l₂ := p)).append_right s
  exact hmove.trans (((ordinary_push_perm x stack).append_left input).trans hswap)

theorem ordinary_trace_perm (input stack : List ℕ) :
    (input ++ stack).Perm (ordinaryOutput input stack) := by
  induction input generalizing stack with
  | nil => simp [ordinaryOutput,ordinaryTrace]
  | cons x input ih =>
    rw [ordinary_output_cons]
    exact (ordinary_transition_perm x input stack).trans ((ih _).append_left _)

theorem central_process_with_fixed_tail (b : ℕ) (input active tail : List ℕ)
    (ha : active.Pairwise (· > ·))
    (ht : (tail ++ [b]).Pairwise (· > ·))
    (hlo : active ≠ [] → ∃ z ∈ active, z < b)
    (hstart : active = [] → input ≠ [] → ∃ x xs, input = x :: xs ∧ x < b)
    (hn : (input ++ active).Nodup) :
    zhaoRightGreedyStack input (active ++ (tail ++ [b])) =
      ordinaryOutput input active ++ (tail ++ [b]) := by
  induction input generalizing active with
  | nil => simp [ordinaryOutput,ordinaryTrace,zhaoRightGreedyStack]
  | cons x input ih =>
    have hxs : x ∉ active := by
      intro h
      exact (List.nodup_cons.mp hn).1 (List.mem_append_right _ h)
    have hxl : active = [] → x < b := by
      intro he
      obtain ⟨y,ys,hy,hyb⟩ := hstart he (by simp)
      exact (List.cons.inj hy).1.symm ▸ hyb
    have hp := central_push_above_fixed_tail b x active tail ha ht hlo hxl hxs
    have hnp := (ordinary_transition_perm x input active).nodup_iff.mp hn
    have hnext : (input ++ (ordinaryDescendingPush x active).2).Nodup :=
      hnp.sublist (List.sublist_append_right _ _)
    have hpD := ordinary_push_decreasing x active ha hxs
    have hl : ∃ z ∈ x :: active, z < b := by
      by_cases he : active = []
      · exact ⟨x,by simp,hxl he⟩
      · obtain ⟨z,hz,hlt⟩ := hlo he
        exact ⟨z,List.mem_cons_of_mem _ hz,hlt⟩
    obtain ⟨u,hu,hult⟩ := ordinary_push_keeps_low b x active hl
    have hnextLow : ∃ z ∈ (ordinaryDescendingPush x active).2, z < b := ⟨u,hu,hult⟩
    have hnextNe : (ordinaryDescendingPush x active).2 ≠ [] := by
      intro he
      rw [he] at hu
      simp at hu
    have hr := ih (ordinaryDescendingPush x active).2 hpD (fun _ => hnextLow)
      (fun h => False.elim (hnextNe h)) hnext
    rw [zhaoRightGreedyStack,hp,ordinary_output_cons]
    change (ordinaryDescendingPush x active).1 ++
      zhaoRightGreedyStack input ((ordinaryDescendingPush x active).2 ++ (tail ++ [b])) = _
    rw [hr,List.append_assoc]


theorem ordinary_saved_decreasing (input stack : List ℕ)
    (hd : stack.Pairwise (· > ·)) (hn : (input ++ stack).Nodup) :
    (ordinaryTrace input stack).2.Pairwise (· > ·) := by
  induction input generalizing stack with
  | nil => exact hd
  | cons x input ih =>
    have hx : x ∉ stack := fun hm =>
      (List.nodup_cons.mp hn).1 (List.mem_append_right _ hm)
    have hp := ordinary_transition_perm x input stack
    have ht := (hp.nodup_iff.mp hn).sublist (List.sublist_append_right _ _)
    exact ih _ (ordinary_push_decreasing x stack hd hx) ht

theorem central_high_prefix (b : ℕ) (input suffix stack : List ℕ)
    (hs : stack.Pairwise (· > ·))
    (hhi : ∀ x ∈ input ++ stack, b < x) (hn : (input ++ stack).Nodup) :
    zhaoRightGreedyStack (input ++ suffix) (stack ++ [b]) =
      (ordinaryTrace input stack).1 ++
      zhaoRightGreedyStack suffix ((ordinaryTrace input stack).2 ++ [b]) := by
  induction input generalizing stack with
  | nil => rfl
  | cons x input ih =>
    have hx : x ∉ stack := fun hm =>
      (List.nodup_cons.mp hn).1 (List.mem_append_right _ hm)
    have hp := central_push_with_least_bottom b x stack (hhi x (by simp))
      (fun y hy => hhi y (List.mem_append_right _ hy)) hs hx
    have hperm := ordinary_transition_perm x input stack
    have hhi' : ∀ y ∈ input ++ (ordinaryDescendingPush x stack).2, b < y := fun y hy =>
      hhi y (hperm.mem_iff.mpr (List.mem_append_right _ hy))
    have hn' := (hperm.nodup_iff.mp hn).sublist (List.sublist_append_right _ _)
    have hh := ih _ (ordinary_push_decreasing x stack hs hx) hhi' hn'
    rw [List.cons_append,zhaoRightGreedyStack,hp]
    simp only [ordinaryTrace]
    change (ordinaryDescendingPush x stack).1 ++
      zhaoRightGreedyStack (input ++ suffix) ((ordinaryDescendingPush x stack).2 ++ [b]) = _
    rw [hh,List.append_assoc]

theorem central_output_split (b : ℕ) (high after : List ℕ)
    (hhi : ∀ x ∈ high, b < x)
    (hfirst : after ≠ [] → ∃ x xs, after = x :: xs ∧ x < b)
    (hnd : (high ++ after).Nodup) :
    zhaoRightGreedyStack (b :: (high ++ after)) [] =
      (ordinaryTrace high []).1 ++ ordinaryOutput after [] ++
        ((ordinaryTrace high []).2 ++ [b]) := by
  rw [zhaoRightGreedyStack]
  change zhaoRightGreedyStack (high ++ after) [b] = _
  have hhigh : ∀ x ∈ high ++ [], b < x := by simpa using hhi
  have hnH : (high ++ []).Nodup := by
    simpa using hnd.sublist (List.sublist_append_left high after)
  have hp := central_high_prefix b high after [] (by simp) hhigh hnH
  simp only [List.nil_append] at hp
  rw [hp]
  have hpop := ordinary_saved_decreasing high [] (by simp) hnH
  have hlt : ∀ x ∈ (ordinaryTrace high []).2, b < x := by
    intro x hx
    have hp := ordinary_trace_perm high []
    apply hhi x
    have hm := hp.mem_iff.mpr (List.mem_append_right _ hx)
    simpa using hm
  have hd : ((ordinaryTrace high []).2 ++ [b]).Pairwise (· > ·) := by
    apply List.pairwise_append.mpr
    exact ⟨hpop,by simp,fun x hx y hy => (List.mem_singleton.mp hy).symm ▸ hlt x hx⟩
  have hnA : (after ++ []).Nodup := by
    simpa using hnd.sublist (List.sublist_append_right high after)
  have ho := central_process_with_fixed_tail b after [] (ordinaryTrace high []).2
    (by simp) hd (by simp) (fun _ => hfirst) hnA
  simp only [List.nil_append] at ho
  rw [ho,List.append_assoc]

-- Express acceptance through descending output groups.

private theorem index_pair_sublist {w : List ℕ} {a b i j : ℕ}
    (ha : w[i]? = some a) (hb : w[j]? = some b) (ht : i < j) :
    [a,b].Sublist w := by
  induction w generalizing i j with
  | nil => simp at ha
  | cons x w ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [List.getElem?_cons_succ] at hb
      cases i with
      | zero =>
        have he : x = a := Option.some.inj ha
        subst x
        exact (List.singleton_sublist.mpr (List.mem_iff_getElem?.mpr ⟨j,hb⟩)).cons_cons a
      | succ i =>
        exact (ih ha hb (by omega)).cons x

private theorem index_triple_sublist {w : List ℕ} {a b c i j k : ℕ}
    (ha : w[i]? = some a) (hb : w[j]? = some b) (hc : w[k]? = some c)
    (hij : i < j) (hjk : j < k) :
    [a,b,c].Sublist w := by
  induction w generalizing i j k with
  | nil => simp at ha
  | cons x w ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases k with
      | zero => omega
      | succ k =>
        simp only [List.getElem?_cons_succ] at hb hc
        cases i with
        | zero =>
          have he : x = a := Option.some.inj ha
          subst x
          exact (index_pair_sublist hb hc (by omega)).cons_cons a
        | succ i =>
          exact (ih ha hb hc (by omega) (by omega)).cons x

def hasCentral231 (w : List ℕ) : Prop :=
  ∃ a b c, [a,b,c].Sublist w ∧ c < a ∧ a < b

theorem central_231_sublist (w : List ℕ) :
    zhaoHasTriple false false zhaoOrder231 w = true ↔ hasCentral231 w := by
  rw [triple_positions]
  constructor
  · rintro ⟨a,i,b,j,c,k,ha,hb,hc,hi,hj,_,_,ht⟩
    exact ⟨a,b,c,index_triple_sublist ha hb hc hi hj,by simpa [zhaoOrder231] using ht⟩
  · rintro ⟨a,b,c,hs,hca,hab⟩
    obtain ⟨f,hf⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.mp hs
    refine ⟨a,f 0,b,f 1,c,f 2,?_,?_,?_,f.strictMono (by decide),f.strictMono (by decide),
      Or.inl rfl,Or.inl rfl,by simp [zhaoOrder231,hca,hab]⟩
    · exact (hf 0).symm
    · exact (hf 1).symm
    · exact (hf 2).symm

theorem ordinary_trace_drain_keeps_low (b : ℕ) (input stack : List ℕ)
    (h : ∃ z ∈ input ++ stack, z < b) :
    ∃ z ∈ (ordinaryTrace input stack).2, z < b := by
  induction input generalizing stack with
  | nil => exact h
  | cons x input ih =>
    apply ih
    obtain ⟨z,hz,hl⟩ := h
    rcases List.mem_cons.mp hz with rfl | hz
    · have ⟨y,hy,hyb⟩ := ordinary_push_keeps_low b z stack ⟨z,by simp,hl⟩
      exact ⟨y,List.mem_append_right _ hy,hyb⟩
    · rcases List.mem_append.mp hz with hz | hz
      · exact ⟨z,List.mem_append_left _ hz,hl⟩
      · have ⟨y,hy,hyb⟩ := ordinary_push_keeps_low b x stack ⟨z,List.mem_cons_of_mem _ hz,hl⟩
        exact ⟨y,List.mem_append_right _ hy,hyb⟩

theorem ordinary_output_minimum_last (input : List ℕ) (hn : input.Nodup)
    (hne : input ≠ []) :
    ∃ pref m, ordinaryOutput input [] = pref ++ [m] ∧ ∀ x ∈ pref, m < x := by
  have hperm : input.Perm (ordinaryOutput input []) := by simpa using ordinary_trace_perm input []
  have hsave := ordinary_saved_decreasing input [] (by simp) (by simpa using hn)
  let vals := input.toFinset
  have hnon : vals.Nonempty := by
    cases input with
    | nil => contradiction
    | cons x input => exact ⟨x,by simp [vals]⟩
  let m := vals.min' hnon
  have hm : m ∈ input := List.mem_toFinset.mp (Finset.min'_mem vals hnon)
  have hg := ordinary_trace_drain_keeps_low (m + 1) input [] ⟨m,by simp [hm],by omega⟩
  have hmin : m ∈ (ordinaryTrace input []).2 := by
    obtain ⟨z,hz,hzm⟩ := hg
    have hinput : z ∈ input :=
      hperm.mem_iff.mpr (List.mem_append_right _ hz)
    have hle := Finset.min'_le vals z (List.mem_toFinset.mpr hinput)
    have he : z = m := by omega
    simpa [he] using hz
  rcases (ordinaryTrace input []).2.eq_nil_or_concat' with he | ⟨saved,last,he⟩
  · rw [he] at hmin
    simp at hmin
  · have hlast : last = m := by
      rw [he] at hmin hsave
      rcases List.mem_append.mp hmin with h | h
      · have hlt := (List.pairwise_append.mp hsave).2.2 m h last (by simp)
        have hinput : last ∈ input := hperm.mem_iff.mpr (List.mem_append_right _ (he.symm ▸ by simp))
        have hle := Finset.min'_le vals last (List.mem_toFinset.mpr hinput)
        omega
      · exact (List.mem_singleton.mp h).symm
    subst last
    let pref := (ordinaryTrace input []).1 ++ saved
    have houtput : ordinaryOutput input [] = pref ++ [m] := by
      unfold ordinaryOutput pref
      rw [he,List.append_assoc]
    refine ⟨pref,m,houtput,?_⟩
    intro z hz
    rw [houtput] at hperm
    have hzI := hperm.mem_iff.mpr (List.mem_append_left [m] hz)
    have hge := Finset.min'_le vals z (List.mem_toFinset.mpr hzI)
    have hmN : ¬ m ∈ pref := by
      have hp : (m :: pref).Perm (pref ++ [m]) := List.perm_cons_append_cons m (by simp)
      exact (List.nodup_cons.mp (hp.nodup_iff.mpr (hperm.nodup_iff.mp hn))).1
    have hne : z ≠ m := fun he => hmN (he ▸ hz)
    omega

theorem descending_iff_avoid231_when_min_last (w : List ℕ) {m : ℕ}
    (hn : w.Nodup) (hmin : ∀ x ∈ w, m < x) :
    ¬ hasCentral231 (w ++ [m]) ↔ (w ++ [m]).Pairwise (· > ·) := by
  constructor
  · intro h
    apply List.pairwise_append.mpr
    refine ⟨?_,by simp,fun x hx y hy => (List.mem_singleton.mp hy).symm ▸ hmin x hx⟩
    apply List.pairwise_of_forall_sublist
    intro a b hab
    have hne : a ≠ b := by simpa using hn.sublist hab
    by_contra! hba
    have hlt : a < b := by omega
    exact h ⟨a,b,m,hab.append (.refl [m]),hmin a (hab.subset (by simp)),hlt⟩
  · intro h
    rintro ⟨a,b,c,hs,_,hab⟩
    have hPair : [a,b].Sublist (w ++ [m]) := (List.sublist_append_left [a,b] [c]).trans hs
    have hh := h.forall_sublist hPair
    omega

theorem ordinary_avoid231_iff_descending (input : List ℕ) (hn : input.Nodup) :
    ¬ hasCentral231 (ordinaryOutput input []) ↔ (ordinaryOutput input []).Pairwise (· > ·) := by
  by_cases he : input = []
  · simp [he,ordinaryOutput,ordinaryTrace,hasCentral231]
  · obtain ⟨pref,m,hout,hmin⟩ := ordinary_output_minimum_last input hn he
    have hperm : input.Perm (ordinaryOutput input []) := by simpa using ordinary_trace_perm input []
    rw [hout] at hperm ⊢
    exact descending_iff_avoid231_when_min_last pref
      ((hperm.nodup_iff.mp hn).sublist (List.sublist_append_left _ _)) hmin


def aboveLetters (b : ℕ) (w : List ℕ) : List ℕ :=
  w.filter (fun x => decide (b < x))

theorem central_above_last_descending (b : ℕ) (w : List ℕ)
    (hn : w.Nodup) (havoid : ¬ hasCentral231 (w ++ [b])) :
    (aboveLetters b w).Pairwise (· > ·) := by
  apply List.pairwise_of_forall_sublist
  intro a c hpair
  have ha : a ∈ aboveLetters b w := hpair.subset (by simp)
  have hba : b < a := of_decide_eq_true (List.mem_filter.mp ha).2
  have hpair' := hpair.trans (List.filter_sublist (p := fun x => decide (b < x)) (l := w))
  have hne : a ≠ c := by simpa using hn.sublist hpair'
  by_contra! h
  exact havoid ⟨a,c,b,hpair'.append (.refl [b]),hba,by omega⟩

private theorem indexed_above_descending {b a c i j : ℕ} {w : List ℕ}
    (hd : (aboveLetters b w).Pairwise (· > ·))
    (ha : w[i]? = some a) (hc : w[j]? = some c) (hij : i < j)
    (hba : b < a) (hbc : b < c) : c < a := by
  have hp := (index_pair_sublist ha hc hij).filter (fun x => decide (b < x))
  exact hd.forall_sublist (by simpa [aboveLetters,hba,hbc] using hp)

private theorem get_before_appended_singleton {w : List ℕ} {b i x : ℕ}
    (hi : i < w.length + 1) (h : (w ++ [b])[i]? = some x) :
    (i < w.length ∧ w[i]? = some x) ∨ (i = w.length ∧ x = b) := by
  by_cases hh : i < w.length
  · exact Or.inl ⟨hh,(List.getElem?_append_left hh).symm.trans h⟩
  · have he : i = w.length := by omega
    right
    refine ⟨he,?_⟩
    rw [he] at h
    simpa [eq_comm] using h

theorem central_avoid_joined_segments (b : ℕ) (emitted middle saved : List ℕ)
    (he : ∀ x ∈ emitted, b < x) (hs : ∀ x ∈ saved, b < x)
    (hD : middle.Pairwise (· > ·))
    (hH : (aboveLetters b (emitted ++ middle ++ saved)).Pairwise (· > ·)) :
    ¬ hasCentral231 ((emitted ++ middle ++ saved) ++ [b]) := by
  let raw := emitted ++ middle ++ saved
  intro hbad
  have hbool := (central_231_sublist (raw ++ [b])).mpr hbad
  obtain ⟨a,i,c,j,q,k,ha,hc,hq,hi,hj,_,_,hcond⟩ := (triple_positions _ _ _ _).mp hbool
  obtain ⟨hqa,hac⟩ : q < a ∧ a < c := by simpa [zhaoOrder231] using hcond
  have hk : k < raw.length + 1 := by
    have hm := (List.getElem?_eq_some_iff.mp hq).1
    simpa using hm
  have hi' : i < raw.length := by omega
  have hj' : j < raw.length := by omega
  have ha' : raw[i]? = some a := (List.getElem?_append_left hi').symm.trans ha
  have hc' : raw[j]? = some c := (List.getElem?_append_left hj').symm.trans hc
  by_cases hba : b < a
  · have h := indexed_above_descending hH ha' hc' hi hba (lt_trans hba hac)
    omega
  have hq' : raw[k]? = some q := by
    rcases get_before_appended_singleton hk hq with h | ⟨_,hq⟩
    · exact h.2
    · omega
  have low_bounds {i x : ℕ} (hx : raw[i]? = some x) (hxb : x ≤ b) :
      emitted.length ≤ i ∧ i < (emitted ++ middle).length := by
    constructor
    · by_contra! h
      have he' : ((emitted ++ middle) ++ saved)[i]? = some x := hx
      rw [List.getElem?_append_left (by simp; omega : i < (emitted ++ middle).length),
        List.getElem?_append_left h] at he'
      have hh := he x (List.mem_iff_getElem?.mpr ⟨i,he'⟩)
      omega
    · by_contra! h
      have hs' : ((emitted ++ middle) ++ saved)[i]? = some x := hx
      rw [List.getElem?_append_right h] at hs'
      have hh := hs x (List.mem_iff_getElem?.mpr ⟨_,hs'⟩)
      omega
  have hAi := low_bounds ha' (by omega)
  have hQk := low_bounds hq' (by omega)
  have hJj : emitted.length ≤ j ∧ j < (emitted ++ middle).length := by omega
  have ha'' : middle[i - emitted.length]? = some a := by
    change ((emitted ++ middle) ++ saved)[i]? = some a at ha'
    rwa [List.getElem?_append_left hAi.2,List.getElem?_append_right hAi.1] at ha'
  have hc'' : middle[j - emitted.length]? = some c := by
    change ((emitted ++ middle) ++ saved)[j]? = some c at hc'
    rwa [List.getElem?_append_left hJj.2,List.getElem?_append_right hJj.1] at hc'
  have h := hD.forall_sublist (index_pair_sublist ha'' hc'' (by omega))
  omega


theorem central_split_acceptance (b : ℕ) (high after : List ℕ)
    (hhi : ∀ x ∈ high, b < x)
    (hfirst : after ≠ [] → ∃ x xs, after = x :: xs ∧ x < b)
    (hn : (high ++ after).Nodup) :
    let emitted := (ordinaryTrace high []).1
    let middle := ordinaryOutput after []
    let saved := (ordinaryTrace high []).2
    zhaoHasTriple false false zhaoOrder231 (zhaoRightGreedyStack (b :: (high ++ after)) []) = false ↔
      middle.Pairwise (· > ·) ∧
        (aboveLetters b (emitted ++ middle ++ saved)).Pairwise (· > ·) := by
  let emitted := (ordinaryTrace high []).1
  let middle := ordinaryOutput after []
  let saved := (ordinaryTrace high []).2
  let raw := emitted ++ middle ++ saved
  have hs : zhaoRightGreedyStack (b :: (high ++ after)) [] = raw ++ [b] := by
    simpa only [emitted,middle,saved,raw,List.append_assoc] using central_output_split b high after hhi hfirst hn
  change zhaoHasTriple false false zhaoOrder231 (zhaoRightGreedyStack (b :: (high ++ after)) []) = false ↔ _
  rw [hs]
  have hp : high.Perm (emitted ++ saved) := by simpa [ordinaryOutput,emitted,saved] using ordinary_trace_perm high []
  have hE : ∀ x ∈ emitted, b < x := fun x hx =>
    hhi x (hp.mem_iff.mpr (List.mem_append_left _ hx))
  have hS : ∀ x ∈ saved, b < x := fun x hx =>
    hhi x (hp.mem_iff.mpr (List.mem_append_right _ hx))
  have hmidPerm : after.Perm middle := by simpa [middle] using ordinary_trace_perm after []
  have hswap : ((emitted ++ saved) ++ after).Perm ((emitted ++ after) ++ saved) := by
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁ := saved) (l₂ := after)).append_left emitted
  have hraw : (high ++ after).Perm raw :=
    (hp.append_right after).trans (hswap.trans ((hmidPerm.append_left emitted).append_right saved))
  have hrn : raw.Nodup := by
    apply hraw.nodup_iff.mp
    simpa using hn
  constructor
  · intro hf
    have ha : ¬ hasCentral231 (raw ++ [b]) := by
      intro h
      have htrue := (central_231_sublist _).mpr h
      rw [hf] at htrue
      contradiction
    have hafterN : after.Nodup := hn.sublist (List.sublist_append_right high after)
    refine ⟨(ordinary_avoid231_iff_descending after hafterN).mp ?_,central_above_last_descending b raw hrn ha⟩
    rintro ⟨a,c,q,hh,hqa,hac⟩
    have hm : middle.Sublist (raw ++ [b]) := by
      apply (List.sublist_append_right emitted middle).trans
      exact (List.sublist_append_left _ saved).trans (List.sublist_append_left _ [b])
    exact ha ⟨a,c,q,hh.trans hm,hqa,hac⟩
  · rintro ⟨hd,hH⟩
    cases hh : zhaoHasTriple false false zhaoOrder231 (raw ++ [b]) with
    | false => rfl
    | true =>
      exact False.elim ((central_avoid_joined_segments b emitted middle saved hE hS hd hH)
        ((central_231_sublist _).mp hh))

-- Decompose the ordinary decreasing stack at a cut or at a minimum.

theorem ordinary_trace_append (u v w : List ℕ) :
    ordinaryOutput (u ++ v) w = (ordinaryTrace u w).1 ++ ordinaryOutput v (ordinaryTrace u w).2 := by
  induction u generalizing w with
  | nil => rfl
  | cons x u ih =>
    rw [List.cons_append,ordinary_output_cons,ih]
    simp only [ordinaryTrace,List.append_assoc]

theorem ordinary_push_above_bottom (b x : ℕ) (w : List ℕ) (h : b ≤ x) :
    ordinaryDescendingPush x (w ++ [b]) =
      ((ordinaryDescendingPush x w).1,(ordinaryDescendingPush x w).2 ++ [b]) := by
  induction w with
  | nil =>
    simp only [List.nil_append,ordinaryDescendingPush,ite_eq_right (Nat.not_lt.mpr h)]
    rfl
  | cons y w ih =>
    by_cases hp : x < y
    · rw [List.cons_append,ordinaryDescendingPush,ite_eq_left hp,ih,ordinaryDescendingPush,ite_eq_left hp]
    · simp only [List.cons_append,ordinaryDescendingPush,ite_eq_right hp]

theorem ordinary_process_above_bottom (b : ℕ) (u w : List ℕ)
    (h : ∀ x ∈ u, b ≤ x) : ordinaryOutput u (w ++ [b]) = ordinaryOutput u w ++ [b] := by
  induction u generalizing w with
  | nil => rfl
  | cons x u ih =>
    rw [ordinary_output_cons,ordinary_push_above_bottom b x w (h x (by simp)),ordinary_output_cons]
    change (ordinaryDescendingPush x w).1 ++ ordinaryOutput u ((ordinaryDescendingPush x w).2 ++ [b]) = _
    rw [ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy)),List.append_assoc]

theorem ordinary_push_flush (x : ℕ) (w : List ℕ) (h : ∀ y ∈ w, x < y) :
    ordinaryDescendingPush x w = (w,[x]) := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    rw [ordinaryDescendingPush,ite_eq_left (h y (by simp)),
      ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

theorem ordinary_output_at_cut (low : ℕ) (u v : List ℕ)
    (hU : ∀ x ∈ u, low < x) :
    ordinaryOutput (u ++ low :: v) [] =
      ordinaryOutput u [] ++ ordinaryOutput v [low] := by
  have h := ordinary_trace_perm u []
  have hhi : ∀ x ∈ (ordinaryTrace u []).2, low < x := by
    intro x hx
    exact hU x (by simpa using h.mem_iff.mpr (List.mem_append_right _ hx))
  rw [ordinary_trace_append,ordinary_output_cons,ordinary_push_flush low _ hhi]
  change (ordinaryTrace u []).1 ++ ((ordinaryTrace u []).2 ++ ordinaryOutput v [low]) = _
  simp only [ordinaryOutput,List.append_assoc]

theorem ordinary_output_at_min (low : ℕ) (u v : List ℕ)
    (hU : ∀ x ∈ u, low < x) (hV : ∀ x ∈ v, low < x) :
    ordinaryOutput (u ++ low :: v) [] =
      (ordinaryOutput u [] ++ ordinaryOutput v []) ++ [low] := by
  rw [ordinary_output_at_cut low u v hU]
  have h := ordinary_process_above_bottom low v [] (fun x hx => (hV x hx).le)
  rw [List.nil_append] at h
  rw [h,List.append_assoc]

def ordinarySortable (w : List ℕ) : Prop :=
  (ordinaryOutput w []).Pairwise (· > ·)

theorem ordinary_sortable_at_min (low : ℕ) (u v : List ℕ)
    (hU : ∀ x ∈ u, low < x) (hV : ∀ x ∈ v, low < x) :
    ordinarySortable (u ++ low :: v) ↔
      ordinarySortable u ∧ ordinarySortable v ∧ ∀ x ∈ u, ∀ y ∈ v, y < x := by
  unfold ordinarySortable
  rw [ordinary_output_at_min low u v hU hV]
  have he : (∀ a ∈ ordinaryOutput u [] ++ ordinaryOutput v [], ∀ b ∈ [low], b < a) := by
    intro x hx y hy
    rw [List.mem_singleton.mp hy]
    rcases List.mem_append.mp hx with hx | hx
    · exact hU x (by simpa using (ordinary_trace_perm u []).mem_iff.mpr hx)
    · exact hV x (by simpa using (ordinary_trace_perm v []).mem_iff.mpr hx)
  have hlast : ((ordinaryOutput u [] ++ ordinaryOutput v []) ++ [low]).Pairwise (· > ·) ↔
      (ordinaryOutput u [] ++ ordinaryOutput v []).Pairwise (· > ·) :=
    ⟨fun h => (List.pairwise_append.mp h).1,fun h => List.pairwise_append.mpr ⟨h,by simp,he⟩⟩
  rw [hlast,List.pairwise_append]
  have hu : ∀ x, x ∈ ordinaryOutput u [] ↔ x ∈ u := fun x => by
    simpa using ((ordinary_trace_perm u []).mem_iff (a := x)).symm
  have hv : ∀ x, x ∈ ordinaryOutput v [] ↔ x ∈ v := fun x => by
    simpa using ((ordinary_trace_perm v []).mem_iff (a := x)).symm
  simp only [hu,hv]

-- Count ordinary sortable words by the Catalan recurrence.

noncomputable def wordsOn (s : Finset ℕ) : Finset (List ℕ) :=
  s.toList.permutations.toFinset

theorem mem_wordsOn (u : List ℕ) (s : Finset ℕ) :
    u ∈ wordsOn s ↔ u.Nodup ∧ u.toFinset = s := by
  rw [wordsOn,List.mem_toFinset,List.mem_permutations]
  constructor
  · intro hp
    exact ⟨hp.nodup_iff.mpr (Finset.nodup_toList _), by ext x; simp [hp.mem_iff]⟩
  · rintro ⟨hn,rfl⟩
    exact (List.perm_ext_iff_of_nodup hn (Finset.nodup_toList _)).mpr (by simp)

noncomputable def ordinaryWords (s : Finset ℕ) : Finset (List ℕ) := by
  classical
  exact (wordsOn s).filter ordinarySortable

theorem mem_ordinaryWords (s : Finset ℕ) (u : List ℕ) :
    u ∈ ordinaryWords s ↔ u.Nodup ∧ u.toFinset = s ∧ ordinarySortable u := by
  classical
  simp [ordinaryWords,mem_wordsOn,and_assoc]

private theorem ordinary_words_empty : ordinaryWords ∅ = {[]} := by
  ext u
  cases u with
  | nil => simp [mem_ordinaryWords,ordinarySortable,ordinaryOutput,ordinaryTrace]
  | cons x u => simp [mem_ordinaryWords]

private theorem descend_finset_unique (v w : List ℕ)
    (hv : v.Pairwise (· > ·)) (hw : w.Pairwise (· > ·)) (he : v.toFinset = w.toFinset) :
    v = w := by
  have hnV := hv.imp (fun {a b : ℕ} h => (ne_of_gt h : a ≠ b))
  have hnW := hw.imp (fun {a b : ℕ} h => (ne_of_gt h : a ≠ b))
  have hp : v.Perm w := (List.perm_ext_iff_of_nodup hnV hnW).mpr (by
    intro x
    simpa only [List.mem_toFinset] using (show x ∈ v.toFinset ↔ x ∈ w.toFinset by rw [he]))
  exact hp.eq_of_pairwise' hv hw



private theorem descending_completion (u v d : List ℕ)
    (hd : d.Pairwise (· > ·)) (hv : v.Pairwise (· > ·))
    (he : u.toFinset ∪ v.toFinset = d.toFinset)
    (hsep : ∀ x ∈ u, ∀ y ∈ v, y < x) (hn : u.Nodup) :
    (d.take u.length).toFinset = u.toFinset ∧ d.drop u.length = v := by
  let sorted := (u.toFinset.sort (· ≥ ·))
  have hs : sorted.Pairwise (· > ·) :=
    (Finset.sortedGT_sort _).pairwise
  have hset : sorted.toFinset = u.toFinset := Finset.sort_toFinset _ _
  have hsort : (sorted ++ v).Pairwise (· > ·) := by
    apply List.pairwise_append.mpr
    refine ⟨hs,hv,?_⟩
    intro x hx y hy
    apply hsep x _ y hy
    apply List.mem_toFinset.mp
    rw [← hset]
    exact List.mem_toFinset.mpr hx
  have heq : d = sorted ++ v := by
    apply descend_finset_unique d _ hd hsort
    rw [List.toFinset_append,hset,he]
  have hlen : sorted.length = u.length := by
    simp [sorted, List.toFinset_card_of_nodup hn]
  rw [heq,List.take_left' hlen,List.drop_left' hlen,hset]
  exact ⟨rfl,rfl⟩


private theorem ordinary_cut_word_mem (m : ℕ) (d u v : List ℕ) (r : ℕ)
    (hd : d.Pairwise (· > ·)) (hgt : ∀ x ∈ d, m < x)
    (hu : u ∈ ordinaryWords (d.take r).toFinset) (hv : v ∈ ordinaryWords (d.drop r).toFinset) :
    u ++ m :: v ∈ ordinaryWords (insert m d.toFinset) := by
  obtain ⟨hnu,huSet,huSort⟩ := (mem_ordinaryWords _ _).mp hu
  obtain ⟨hnv,hvSet,hvSort⟩ := (mem_ordinaryWords _ _).mp hv
  have hmemU : ∀ x ∈ u, x ∈ d.take r := fun x hx =>
    List.mem_toFinset.mp (huSet ▸ List.mem_toFinset.mpr hx)
  have hmemV : ∀ x ∈ v, x ∈ d.drop r := fun x hx =>
    List.mem_toFinset.mp (hvSet ▸ List.mem_toFinset.mpr hx)
  have hdisj : ∀ x ∈ u, ∀ y ∈ v, y < x := by
    intro x hx y hy
    have hp : (d.take r ++ d.drop r).Pairwise (· > ·) := by simpa using hd
    exact (List.pairwise_append.mp hp).2.2 x (hmemU x hx) y (hmemV y hy)
  have hleft : ∀ x ∈ u, m < x := fun x hx => hgt x (List.mem_of_mem_take (hmemU x hx))
  have hright : ∀ x ∈ v, m < x := fun x hx => hgt x (List.mem_of_mem_drop (hmemV x hx))
  have hnd : (u ++ m :: v).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hnu,List.nodup_cons.mpr ⟨?_,hnv⟩,?_⟩
    · exact fun hm => (Nat.lt_irrefl _) (hright m hm)
    · intro x hx y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ne_of_gt (hleft x hx)
      · exact ne_of_gt (hdisj x hx y hy)
  have hset : (u ++ m :: v).toFinset = insert m d.toFinset := by
    rw [List.toFinset_append,huSet,List.toFinset_cons,hvSet,Finset.union_insert]
    congr 1
    rw [← List.toFinset_append,List.take_append_drop]
  exact (mem_ordinaryWords _ _).mpr ⟨hnd,hset,
    (ordinary_sortable_at_min m u v hleft hright).mpr ⟨huSort,hvSort,hdisj⟩⟩

private theorem takeWhile_ne_split (m : ℕ) (w z : List ℕ) (hm : m ∉ w) :
    (w ++ m :: z).takeWhile (· != m) = w := by
  induction w with
  | nil => simp
  | cons x w ih =>
    obtain ⟨hx,hw⟩ := (show m ≠ x ∧ m ∉ w by simpa using hm)
    simp [hx.symm,ih hw]

private theorem ordinary_cut_card (m : ℕ) (d : List ℕ)
    (hd : d.Pairwise (· > ·)) (hgt : ∀ x ∈ d, m < x) :
    (ordinaryWords (insert m d.toFinset)).card =
      ∑ r ∈ Finset.range (d.length + 1),
        (ordinaryWords (d.take r).toFinset).card * (ordinaryWords (d.drop r).toFinset).card := by
  let cuts := (Finset.range (d.length + 1)).sigma
    (fun r => (ordinaryWords (d.take r).toFinset) ×ˢ (ordinaryWords (d.drop r).toFinset))
  have hnD : d.Nodup := hd.imp (fun {x y} h => ne_of_gt h)
  have hcard : cuts.card = (ordinaryWords (insert m d.toFinset)).card := by
    refine Finset.card_bij (s := cuts) (fun a _ => a.2.1 ++ m :: a.2.2) ?_ ?_ ?_
    · intro a ha
      obtain ⟨_,hm⟩ := Finset.mem_sigma.mp ha
      obtain ⟨hu,hv⟩ := Finset.mem_product.mp hm
      exact ordinary_cut_word_mem m d _ _ a.1 hd hgt hu hv
    · rintro ⟨r,u,v⟩ h₁ ⟨s,w,z⟩ h₂ he
      obtain ⟨hr,h₁⟩ := Finset.mem_sigma.mp h₁
      obtain ⟨hs,h₂⟩ := Finset.mem_sigma.mp h₂
      have hu := (mem_ordinaryWords _ _).mp (Finset.mem_product.mp h₁).1
      have hw := (mem_ordinaryWords _ _).mp (Finset.mem_product.mp h₂).1
      have hnot (k : ℕ) (b : List ℕ) (hb : b.toFinset = (d.take k).toFinset) : m ∉ b := by
        intro hm
        have ht : m ∈ d.take k := List.mem_toFinset.mp (hb ▸ List.mem_toFinset.mpr hm)
        exact Nat.lt_irrefl m (hgt m (List.mem_of_mem_take ht))
      have huw : u = w := by
        have hnotU := hnot r u hu.2.1
        have hnotW := hnot s w hw.2.1
        simpa only [takeWhile_ne_split m u v hnotU,takeWhile_ne_split m w z hnotW] using
          congrArg (List.takeWhile (· != m)) he
      have hlen (k : ℕ) (b : List ℕ) (hb : b.Nodup) (ht : b.toFinset = (d.take k).toFinset)
          (hk : k ∈ Finset.range (d.length + 1)) : b.length = k := by
        rw [← List.toFinset_card_of_nodup hb,ht,List.toFinset_card_of_nodup (hnD.sublist (List.take_sublist _ _)),
          List.length_take,min_eq_left (by simpa using hk)]
      have hrs : r = s :=
        (hlen r u hu.1 hu.2.1 hr).symm.trans ((congrArg List.length huw).trans (hlen s w hw.1 hw.2.1 hs))
      have hvz : v = z := by
        have he' : u ++ m :: v = w ++ m :: z := he
        rw [← huw] at he'
        exact (List.cons.inj (List.append_cancel_left he')).2
      exact congrArg₂ (fun i x => (⟨i,x⟩ : Sigma (fun _ : ℕ => List ℕ × List ℕ))) hrs
        (Prod.ext huw hvz)
    · intro w hw
      obtain ⟨hn,he,ha⟩ := (mem_ordinaryWords _ _).mp hw
      have hm : m ∈ w := List.mem_toFinset.mp (he ▸ Finset.mem_insert_self _ _)
      obtain ⟨u,v,rfl⟩ := List.append_of_mem hm
      have hnd := List.nodup_append.mp hn
      have huD : ∀ x ∈ u, x ∈ d := by
        intro x hx
        have hm : x ∈ insert m d.toFinset := he ▸ List.mem_toFinset.mpr (List.mem_append_left _ hx)
        exact List.mem_toFinset.mp ((Finset.mem_insert.mp hm).resolve_left
          (hnd.2.2 x hx m (by simp)))
      have hvD : ∀ x ∈ v, x ∈ d := by
        intro x hx
        have hm : x ∈ insert m d.toFinset := he ▸ List.mem_toFinset.mpr
          (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
        have hn : x ≠ m := by rintro rfl; exact (List.nodup_cons.mp hnd.2.1).1 hx
        exact List.mem_toFinset.mp ((Finset.mem_insert.mp hm).resolve_left hn)
      have hUnion : u.toFinset ∪ v.toFinset = d.toFinset := by
        ext x
        simp only [Finset.mem_union,List.mem_toFinset]
        constructor
        · exact fun hx => hx.elim (huD x) (hvD x)
        · intro hx
          have hxm : x ≠ m := ne_of_gt (hgt x hx)
          have hmem : x ∈ u ++ m :: v := List.mem_toFinset.mp
            (he.symm ▸ Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx))
          simp only [List.mem_append,List.mem_cons] at hmem
          exact hmem.elim Or.inl (fun hy => Or.inr (hy.resolve_left hxm))
      obtain ⟨hu,hv,hsep⟩ := (ordinary_sortable_at_min m u v (fun x hx => hgt x (huD x hx))
        (fun x hx => hgt x (hvD x hx))).mp ha
      let sortedV := v.toFinset.sort (· ≥ ·)
      have hsd : sortedV.Pairwise (· > ·) := (Finset.sortedGT_sort _).pairwise
      have hset : sortedV.toFinset = v.toFinset := Finset.sort_toFinset _ _
      have hsep' : ∀ x ∈ u, ∀ y ∈ sortedV, y < x := by
        intro x hx y hy
        exact hsep x hx y (List.mem_toFinset.mp (hset ▸ List.mem_toFinset.mpr hy))
      have ⟨htake,hdrop⟩ := descending_completion u sortedV d hd hsd
        (by rw [hset,hUnion]) hsep' hnd.1
      have hlen : u.length ≤ d.length := by
        rw [← List.toFinset_card_of_nodup hnd.1]
        exact (Finset.card_le_card (show u.toFinset ⊆ d.toFinset from
          fun x hx => List.mem_toFinset.mpr (huD x (List.mem_toFinset.mp hx)))).trans (List.toFinset_card_le d)
      refine ⟨⟨u.length,u,v⟩, Finset.mem_sigma.mpr ⟨by simpa,Finset.mem_product.mpr ⟨?_,?_⟩⟩,rfl⟩
      · exact (mem_ordinaryWords _ _).mpr ⟨hnd.1,htake.symm,hu⟩
      · exact (mem_ordinaryWords _ _).mpr ⟨(List.nodup_cons.mp hnd.2.1).2,by rw [hdrop,hset],hv⟩
  rw [← hcard]
  unfold cuts
  simp only [Finset.card_sigma,Finset.card_product]

theorem ordinary_catalan (s : Finset ℕ) : (ordinaryWords s).card = catalan s.card := by
  induction hcard : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases he : s = ∅
    · subst s
      simp [ordinary_words_empty, ← hcard]
    have hnon : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
    let m := s.min' hnon
    have hms : m ∈ s := Finset.min'_mem _ _
    let d := (s.erase m).sort (· ≥ ·)
    have hd : d.Pairwise (· > ·) := (Finset.sortedGT_sort _).pairwise
    have hn : d.Nodup := hd.imp (fun {a b} h => ne_of_gt h)
    have hdset : d.toFinset = s.erase m := Finset.sort_toFinset _ _
    have hwhole : insert m d.toFinset = s := by rw [hdset,Finset.insert_erase hms]
    have hlen : d.length + 1 = n := by
      dsimp [d]
      rw [Finset.length_sort,Finset.card_erase_of_mem hms,hcard]
      have hpos := Finset.card_pos.mpr hnon
      omega
    have hgt : ∀ x ∈ d, m < x := by
      intro x hx
      have hm := Finset.mem_erase.mp (hdset ▸ List.mem_toFinset.mpr hx : x ∈ s.erase m)
      exact lt_of_le_of_ne (Finset.min'_le s x hm.2) hm.1.symm
    have hcut := ordinary_cut_card m d hd hgt
    rw [hwhole] at hcut
    rw [hcut, ← hlen,catalan_succ]
    rw [← Finset.sum_range (fun j : ℕ => catalan j * catalan (d.length - j))]
    apply Finset.sum_congr rfl
    intro r hr
    have hr' : r ≤ d.length := by simpa using hr
    have htake : (d.take r).toFinset.card = r := by
      rw [List.toFinset_card_of_nodup (hn.sublist (List.take_sublist _ _)),
        List.length_take,min_eq_left hr']
    have hdrop : (d.drop r).toFinset.card = d.length - r := by
      rw [List.toFinset_card_of_nodup (hn.sublist (List.drop_sublist _ _)),List.length_drop]
    rw [ih r (by omega) _ htake,ih (d.length - r) (by omega) _ hdrop]

-- Relate the descending high-letter groups to consecutive intervals of ranks.

def preservesOrderOn (f : ℕ → ℕ) (w : List ℕ) : Prop :=
  ∀ x ∈ w, ∀ y ∈ w, f x < f y ↔ x < y

theorem ordinary_push_map (f : ℕ → ℕ) (x : ℕ) (w : List ℕ)
    (ho : preservesOrderOn f (x :: w)) :
    ordinaryDescendingPush (f x) (w.map f) =
      (((ordinaryDescendingPush x w).1).map f,((ordinaryDescendingPush x w).2).map f) := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    have hcmp := ho x (by simp) y (by simp)
    have ho' : preservesOrderOn f (x :: w) := by
      intro a ha b hb
      exact ho a ((List.Sublist.cons y (.refl w)).cons_cons x |>.subset ha)
        b ((List.Sublist.cons y (.refl w)).cons_cons x |>.subset hb)
    by_cases h : x < y
    · simp only [List.map_cons,ordinaryDescendingPush,ite_eq_left h,ite_eq_left (hcmp.mpr h),ih ho']
    · have h' : ¬ f x < f y := fun hc => h (hcmp.mp hc)
      simp only [List.map_cons,ordinaryDescendingPush,ite_eq_right h,ite_eq_right h',List.map_nil]

theorem ordinary_trace_map (f : ℕ → ℕ) (input stack : List ℕ)
    (ho : preservesOrderOn f (input ++ stack)) :
    ordinaryTrace (input.map f) (stack.map f) =
      (((ordinaryTrace input stack).1).map f,((ordinaryTrace input stack).2).map f) := by
  induction input generalizing stack with
  | nil => rfl
  | cons x input ih =>
    have hpush : preservesOrderOn f (x :: stack) := by
      intro a ha b hb
      have hs : (x :: stack).Sublist ((x :: input) ++ stack) :=
        (List.sublist_append_right input stack).cons_cons x
      exact ho a (hs.subset ha) b (hs.subset hb)
    have hnext : preservesOrderOn f (input ++ (ordinaryDescendingPush x stack).2) := by
      intro a ha b hb
      have hp := ordinary_transition_perm x input stack
      exact ho a (hp.mem_iff.mpr (List.mem_append_right _ ha))
        b (hp.mem_iff.mpr (List.mem_append_right _ hb))
    simp only [List.map_cons,ordinaryTrace,ordinary_push_map _ _ _ hpush,ih _ hnext,
      List.map_append]

theorem ordinary_output_map (f : ℕ → ℕ) (input : List ℕ)
    (ho : preservesOrderOn f input) :
    ordinaryOutput (input.map f) [] = (ordinaryOutput input []).map f := by
  have h := ordinary_trace_map f input [] (by simpa using ho)
  simp only [List.map_nil] at h
  simp [ordinaryOutput,h,List.map_append]

theorem ordinary_sortable_map_iff (f : ℕ → ℕ) (input : List ℕ)
    (ho : preservesOrderOn f input) :
    ordinarySortable (input.map f) ↔ ordinarySortable input := by
  unfold ordinarySortable
  rw [ordinary_output_map f input ho,List.pairwise_map]
  have hperm : input.Perm (ordinaryOutput input []) := by simpa using ordinary_trace_perm input []
  apply List.Pairwise.iff_of_mem
  intro x y hx hy
  exact ho y (hperm.mem_iff.mpr hy) x (hperm.mem_iff.mpr hx)

def moveMiddleHighs (b k l : ℕ) (x : ℕ) : ℕ :=
  if b < x ∧ x ≤ b + k then x + l
  else if b + k < x ∧ x ≤ b + k + l then x - k
  else x

theorem moveMiddleHighs_inverse (b k l x : ℕ) :
    moveMiddleHighs b l k (moveMiddleHighs b k l x) = x := by
  unfold moveMiddleHighs
  split_ifs <;> omega

theorem moveMiddleHighs_same_side (b k l x : ℕ) :
    b < moveMiddleHighs b k l x ↔ b < x := by
  unfold moveMiddleHighs
  split <;> try omega
  split <;> omega

theorem moveMiddleHighs_range (n b k l x : ℕ) (h : b + k + l < n) :
    moveMiddleHighs b k l x < n ↔ x < n := by
  unfold moveMiddleHighs
  split <;> try omega
  split <;> omega


private theorem interval_desc_mem (start count x : ℕ) :
    x ∈ (List.range' start count).reverse ↔ start ≤ x ∧ x < start + count := by simp

private theorem interval_descending (start count : ℕ) :
    ((List.range' start count).reverse).Pairwise (· > ·) := by
  rw [List.pairwise_reverse]
  exact List.pairwise_lt_range' (s := start) (n := count)

theorem central_rank_intervals (n b : ℕ) (emitted second third : List ℕ)
    (hn : b < n)
    (hd : (emitted ++ second ++ third).Pairwise (· > ·))
    (hmem : ∀ x, x ∈ emitted ++ second ++ third ↔ b < x ∧ x < n) :
    b + third.length + second.length < n ∧
      (∀ x ∈ emitted, b + third.length + second.length < x) ∧
      (∀ x ∈ second, b + third.length < x ∧ x ≤ b + third.length + second.length) ∧
      (∀ x ∈ third, b < x ∧ x ≤ b + third.length) := by
  let high := (List.range' (b + 1) (n - (b + 1))).reverse
  have hcanon : ∀ x, x ∈ high ↔ b < x ∧ x < n := by
    intro x
    change x ∈ (List.range' (b+1) (n-(b+1))).reverse ↔ _
    rw [interval_desc_mem]
    omega
  have hp : (emitted ++ second ++ third).Perm high := by
    apply (List.perm_ext_iff_of_nodup (hd.imp (fun {a c} h => ne_of_gt h))
      ((interval_descending _ _).imp (fun {a c} h => ne_of_gt h))).mpr
    intro x
    exact (hmem x).trans (hcanon x).symm
  have hsize : emitted.length + second.length + third.length = n - (b + 1) := by
    simpa [high, Nat.add_assoc] using hp.length_eq
  let e := (List.range' (b + 1 + third.length + second.length) emitted.length).reverse
  let s := (List.range' (b + 1 + third.length) second.length).reverse
  let t := (List.range' (b + 1) third.length).reverse
  have hexp : e ++ s ++ t = high := by
    unfold e s t high
    rw [← List.reverse_append, ← List.reverse_append,
      List.range'_append_1, List.range'_append_1]
    have hh : third.length + (second.length + emitted.length) = n - (b + 1) := by omega
    rw [hh]
  have hnE : e.length = emitted.length := by simp [e]
  have hnS : s.length = second.length := by simp [s]
  have hEq := (hp.eq_of_pairwise' hd (interval_descending _ _)).trans hexp.symm
  have he : emitted = e := List.append_inj_left (by simpa only [List.append_assoc] using hEq) hnE.symm
  have htail : second ++ third = s ++ t := by
    have hh : emitted ++ (second ++ third) = e ++ (s ++ t) := by
      simpa only [List.append_assoc] using hEq
    rw [← he] at hh
    exact List.append_cancel_left hh
  have hse : second = s := List.append_inj_left htail hnS.symm
  have hte : third = t := by
    rw [← hse] at htail
    exact List.append_cancel_left htail
  refine ⟨by omega,?_,?_,?_⟩
  · intro x hx
    have hm := (interval_desc_mem _ _ x).mp (show x ∈ e from he ▸ hx)
    omega
  · intro x hx
    have hm := (interval_desc_mem _ _ x).mp (show x ∈ s from hse ▸ hx)
    omega
  · intro x hx
    have hm := (interval_desc_mem _ _ x).mp (show x ∈ t from hte ▸ hx)
    omega

-- Exchange adjacent rank intervals while preserving each stack trace.

theorem moveMiddleHighs_preservesOuter (b k l : ℕ) (w : List ℕ)
    (hw : ∀ x ∈ w, (b < x ∧ x ≤ b + k) ∨ b + k + l < x) :
    preservesOrderOn (moveMiddleHighs b k l) w := by
  intro x hx y hy
  rcases hw x hx with hx | hx <;> rcases hw y hy with hy | hy <;>
    unfold moveMiddleHighs <;> split_ifs <;> omega

theorem moveMiddleHighs_preservesInner (b k l : ℕ) (w : List ℕ)
    (hw : ∀ x ∈ w, x ≤ b ∨ (b + k < x ∧ x ≤ b + k + l)) :
    preservesOrderOn (moveMiddleHighs b k l) w := by
  intro x hx y hy
  rcases hw x hx with hx | hx <;> rcases hw y hy with hy | hy <;>
    unfold moveMiddleHighs <;> split_ifs <;> omega

theorem moveMiddleHighs_injective (b k l : ℕ) : Function.Injective (moveMiddleHighs b k l) :=
  (show Function.LeftInverse (moveMiddleHighs b l k) (moveMiddleHighs b k l) from
    moveMiddleHighs_inverse b k l).injective

def centralHighPrefix (b : ℕ) (w : List ℕ) : List ℕ :=
  w.takeWhile (fun x => decide (b < x))

def centralAfterHighPrefix (b : ℕ) (w : List ℕ) : List ℕ :=
  w.dropWhile (fun x => decide (b < x))

theorem central_cut_append (b : ℕ) (w : List ℕ) :
    centralHighPrefix b w ++ centralAfterHighPrefix b w = w :=
  List.takeWhile_append_dropWhile

theorem central_cut_high (b : ℕ) (w : List ℕ) :
    ∀ x ∈ centralHighPrefix b w, b < x := by
  intro x hx
  apply of_decide_eq_true
  exact List.mem_takeWhile_imp (p := fun y => decide (b < y)) hx

private theorem central_dropWhile_head (b : ℕ) (w : List ℕ) (x : ℕ) (xs : List ℕ)
    (hc : centralAfterHighPrefix b w = x :: xs) : ¬ b < x := by
  induction w with
  | nil => simp [centralAfterHighPrefix] at hc
  | cons y w ih =>
    by_cases hy : b < y
    · exact ih (by simpa [centralAfterHighPrefix, List.dropWhile_cons, hy] using hc)
    · have he : y = x := (List.cons.inj
        (by simpa [centralAfterHighPrefix, List.dropWhile_cons, hy] using hc)).1
      simpa [he] using hy

theorem central_cut_low (b : ℕ) (w : List ℕ) (hw : b ∉ w)
    (h : centralAfterHighPrefix b w ≠ []) :
    ∃ x xs, centralAfterHighPrefix b w = x :: xs ∧ x < b := by
  cases hc : centralAfterHighPrefix b w with
  | nil => contradiction
  | cons x xs =>
    refine ⟨x, xs, rfl, ?_⟩
    have hm : x ∈ w := by
      rw [← central_cut_append b w, hc]
      exact List.mem_append_right _ (by simp)
    have hn := central_dropWhile_head b w x xs hc
    exact lt_of_le_of_ne (Nat.le_of_not_gt hn) (fun e => hw (e ▸ hm))

theorem central_cut_map (b k l : ℕ) (w : List ℕ) :
    let f := moveMiddleHighs b k l
    centralHighPrefix b (w.map f) = (centralHighPrefix b w).map f ∧
      centralAfterHighPrefix b (w.map f) = (centralAfterHighPrefix b w).map f := by
  simp [centralHighPrefix, centralAfterHighPrefix, List.takeWhile_map, List.dropWhile_map,
    Function.comp_def, moveMiddleHighs_same_side]


theorem aboveLetters_map_middleHighs (b k l : ℕ) (w : List ℕ) :
    aboveLetters b (w.map (moveMiddleHighs b k l)) =
      (aboveLetters b w).map (moveMiddleHighs b k l) := by
  simp [aboveLetters, List.filter_map, Function.comp_def, moveMiddleHighs_same_side]

private theorem middleHighs_sendsBottom (b k l x : ℕ) (h : b < x ∧ x ≤ b + k) :
    moveMiddleHighs b k l x = x + l := by
  simp [moveMiddleHighs, h]

private theorem middleHighs_sendsMiddle (b k l x : ℕ)
    (h : b + k < x ∧ x ≤ b + k + l) : moveMiddleHighs b k l x = x - k := by
  have hx : ¬ (b < x ∧ x ≤ b + k) := by omega
  simp [moveMiddleHighs, hx, h]

private theorem middleHighs_fixesTop (b k l x : ℕ) (h : b + k + l < x) :
    moveMiddleHighs b k l x = x := by
  have h1 : ¬ (b < x ∧ x ≤ b + k) := by omega
  have h2 : ¬ (b + k < x ∧ x ≤ b + k + l) := by omega
  simp [moveMiddleHighs, h1, h2]

theorem middleHighs_reorders (b k l : ℕ) (e m s : List ℕ)
    (he : ∀ x ∈ e, b + k + l < x)
    (hm : ∀ x ∈ m, b + k < x ∧ x ≤ b + k + l)
    (hs : ∀ x ∈ s, b < x ∧ x ≤ b + k)
    (hd : (e ++ m ++ s).Pairwise (· > ·)) :
    let f := moveMiddleHighs b k l
    (e.map f ++ s.map f ++ m.map f).Pairwise (· > ·) := by
  dsimp
  have ⟨⟨hde, hdm, _⟩, hds, _⟩ :=
    List.pairwise_append.mp hd |>.imp_left (List.pairwise_append.mp)
  let f := moveMiddleHighs b k l
  have he' : (e.map f).Pairwise (· > ·) := by
    rw [List.pairwise_map]
    apply hde.imp_of_mem
    intro x y hx hy hxy
    change moveMiddleHighs b k l y < moveMiddleHighs b k l x
    rw [middleHighs_fixesTop b k l x (he x hx), middleHighs_fixesTop b k l y (he y hy)]
    exact hxy
  have hs' : (s.map f).Pairwise (· > ·) := by
    rw [List.pairwise_map]
    apply hds.imp_of_mem
    intro x y hx hy hxy
    change moveMiddleHighs b k l y < moveMiddleHighs b k l x
    rw [middleHighs_sendsBottom b k l x (hs x hx), middleHighs_sendsBottom b k l y (hs y hy)]
    omega
  have hm' : (m.map f).Pairwise (· > ·) := by
    rw [List.pairwise_map]
    apply hdm.imp_of_mem
    intro x y hx hy hxy
    change moveMiddleHighs b k l y < moveMiddleHighs b k l x
    rw [middleHighs_sendsMiddle b k l x (hm x hx), middleHighs_sendsMiddle b k l y (hm y hy)]
    have := (hm y hy).1
    omega
  change (e.map f ++ s.map f ++ m.map f).Pairwise (· > ·)
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨he', hs', ?_⟩, hm', ?_⟩
  · intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    simp only [f]
    rw [middleHighs_fixesTop b k l u (he u hu), middleHighs_sendsBottom b k l v (hs v hv)]
    have := he u hu
    have := (hs v hv).2
    omega
  · intro x hx y hy
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    simp only [f]
    rw [middleHighs_sendsMiddle b k l v (hm v hv)]
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      simp only [f]
      rw [middleHighs_fixesTop b k l u (he u hu)]
      have := he u hu
      have := (hm v hv).2
      omega
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      simp only [f]
      rw [middleHighs_sendsBottom b k l u (hs u hu)]
      have := (hs u hu).1
      have := (hm v hv).2
      omega

-- Characterize the two sorting orders using the same three groups.

theorem aboveLetters_mem (b x : ℕ) (w : List ℕ) :
    x ∈ aboveLetters b w ↔ x ∈ w ∧ b < x := by simp [aboveLetters]

theorem aboveLetters_append (b : ℕ) (u w : List ℕ) :
    aboveLetters b (u ++ w) = aboveLetters b u ++ aboveLetters b w := by
  simp [aboveLetters]

theorem aboveLetters_fixed (b : ℕ) (w : List ℕ) (h : ∀ x ∈ w, b < x) :
    aboveLetters b w = w := by
  apply List.filter_eq_self.mpr
  intro x hx
  exact decide_eq_true (h x hx)

theorem ordinary_trace_output_append (input : List ℕ) :
    ordinaryOutput input [] = (ordinaryTrace input []).1 ++ (ordinaryTrace input []).2 := rfl

theorem ordinary_output_split (b : ℕ) (u w : List ℕ)
    (hu : ∀ x ∈ u, b < x)
    (hw : w ≠ [] → ∃ x xs, w = x :: xs ∧ x < b) :
    ordinaryOutput (u ++ w) [] = ordinaryOutput u [] ++ ordinaryOutput w [] := by
  by_cases he : w = []
  · subst w
    simp [ordinaryOutput, ordinaryTrace]
  obtain ⟨x,xs,rfl,hx⟩ := hw he
  rw [ordinary_output_at_cut x u xs (fun y hy => lt_trans hx (hu y hy))]
  rw [ordinary_output_cons]
  simp [ordinaryDescendingPush]

theorem ordinary_sorted_split (b : ℕ) (u w : List ℕ)
    (hu : ∀ x ∈ u, b < x)
    (hw : w ≠ [] → ∃ x xs, w = x :: xs ∧ x < b) :
    let first := ordinaryOutput u []
    let last := ordinaryOutput w []
    ordinarySortable (u ++ w) ↔
      last.Pairwise (· > ·) ∧ (first ++ aboveLetters b last).Pairwise (· > ·) := by
  dsimp
  let first := ordinaryOutput u []
  let last := ordinaryOutput w []
  change (ordinaryOutput (u ++ w) []).Pairwise (· > ·) ↔
    last.Pairwise (· > ·) ∧ (first ++ aboveLetters b last).Pairwise (· > ·)
  rw [ordinary_output_split b u w hu hw]
  have hh : ∀ x ∈ first, b < x := by
    intro x hx
    exact hu x (by simpa [first] using (ordinary_trace_perm u []).mem_iff.mpr hx)
  change (first ++ last).Pairwise (· > ·) ↔
    last.Pairwise (· > ·) ∧ (first ++ aboveLetters b last).Pairwise (· > ·)
  constructor
  · intro h
    have hf : (aboveLetters b last).Sublist last := List.filter_sublist
    exact ⟨(List.pairwise_append.mp h).2.1, h.sublist (hf.append_left first)⟩
  · rintro ⟨hLast,hHi⟩
    obtain ⟨hFirst, _, hCross⟩ := List.pairwise_append.mp hHi
    refine List.pairwise_append.mpr ⟨hFirst,hLast,?_⟩
    intro x hx y hy
    by_cases hb : b < y
    · exact hCross x hx y ((aboveLetters_mem b y last).mpr ⟨hy,hb⟩)
    · exact lt_of_le_of_lt (Nat.le_of_not_gt hb) (hh x hx)


theorem central_high_blocks (n b : ℕ) (u w : List ℕ) (hu : ∀ x ∈ u, b < x)
    (hw : ∀ x, x ∈ u ++ w ↔ x < n ∧ x ≠ b) :
    let emitted := (ordinaryTrace u []).1
    let saved := (ordinaryTrace u []).2
    let middle := aboveLetters b (ordinaryOutput w [])
    (∀ x ∈ emitted, b < x) ∧ (∀ x ∈ saved, b < x) ∧
      (∀ x, x ∈ emitted ++ saved ++ middle ↔ b < x ∧ x < n) ∧
      (∀ x, x ∈ emitted ++ middle ++ saved ↔ b < x ∧ x < n) := by
  dsimp
  let emitted := (ordinaryTrace u []).1
  let saved := (ordinaryTrace u []).2
  let middle := aboveLetters b (ordinaryOutput w [])
  have hU : ∀ x, x ∈ emitted ++ saved ↔ x ∈ u := fun x => by
    simpa [emitted, saved, ordinaryOutput] using
      ((ordinary_trace_perm u []).mem_iff (a := x)).symm
  have hW : ∀ x, x ∈ middle ↔ x ∈ w ∧ b < x := by
    intro x
    change x ∈ aboveLetters b (ordinaryOutput w []) ↔ _
    rw [aboveLetters_mem]
    simpa using show (x ∈ ordinaryOutput w [] ∧ b < x ↔ x ∈ w ∧ b < x) from
      and_congr (by simpa using ((ordinary_trace_perm w []).mem_iff (a := x)).symm) Iff.rfl
  have hmem : ∀ x, x ∈ emitted ++ saved ++ middle ↔ b < x ∧ x < n := by
    intro x
    rw [List.mem_append, hU, hW]
    have hx := hw x
    rw [List.mem_append] at hx
    constructor
    · rintro (h | ⟨h, hlt⟩)
      · exact ⟨hu x h, (hx.mp (Or.inl h)).1⟩
      · exact ⟨hlt, (hx.mp (Or.inr h)).1⟩
    · rintro ⟨hgt, hlt⟩
      rcases hx.mpr ⟨hlt, ne_of_gt hgt⟩ with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hgt⟩
  refine ⟨fun x hx => hu x ((hU x).mp (List.mem_append_left _ hx)),
    fun x hx => hu x ((hU x).mp (List.mem_append_right _ hx)), hmem, ?_⟩
  intro x
  change x ∈ emitted ++ middle ++ saved ↔ _
  rw [← hmem x]
  simp only [List.mem_append]
  tauto

theorem central_mem_high_or_low (n b : ℕ) (u w : List ℕ) (hu : ∀ x ∈ u, b < x)
    (hw : ∀ x, x ∈ u ++ w ↔ x < n ∧ x ≠ b) (hb : b < n)
    (hsort : (let emitted := (ordinaryTrace u []).1
              let saved := (ordinaryTrace u []).2
              let middle := aboveLetters b (ordinaryOutput w [])
              (emitted ++ middle ++ saved).Pairwise (· > ·))) :
    let e := (ordinaryTrace u []).1
    let s := (ordinaryTrace u []).2
    let m := aboveLetters b (ordinaryOutput w [])
    s.length + m.length + b < n ∧
      (∀ x ∈ e, b + s.length + m.length < x) ∧
      (∀ x ∈ s, b < x ∧ x ≤ b + s.length) ∧
      (∀ x ∈ m, b + s.length < x ∧ x ≤ b + s.length + m.length) := by
  dsimp at hsort ⊢
  have ⟨_, _, _, hm⟩ := central_high_blocks n b u w hu hw
  have ⟨hl, he, hm', hs⟩ := central_rank_intervals n b (ordinaryTrace u []).1
    (aboveLetters b (ordinaryOutput w [])) (ordinaryTrace u []).2 hb hsort hm
  exact ⟨by omega,he,hs,hm'⟩


theorem central_sorted_split (b : ℕ) (u w : List ℕ)
    (hu : ∀ x ∈ u, b < x)
    (hw : w ≠ [] → ∃ x xs, w = x :: xs ∧ x < b)
    (hn : (u ++ w).Nodup) :
    let e := (ordinaryTrace u []).1
    let s := (ordinaryTrace u []).2
    let output := ordinaryOutput w []
    let m := aboveLetters b output
    zhaoHasTriple false false zhaoOrder231 (zhaoRightGreedyStack (b :: (u ++ w)) []) = false ↔
      output.Pairwise (· > ·) ∧ (e ++ m ++ s).Pairwise (· > ·) := by
  dsimp
  have hcut := central_split_acceptance b u w hu hw hn
  dsimp at hcut
  rw [hcut]
  have hE : ∀ x ∈ (ordinaryTrace u []).1, b < x := by
    intro x hx
    apply hu
    simpa using ((ordinary_trace_perm u []).mem_iff (a := x)).mpr (List.mem_append_left _ hx)
  have hS : ∀ x ∈ (ordinaryTrace u []).2, b < x := by
    intro x hx
    apply hu
    simpa using ((ordinary_trace_perm u []).mem_iff (a := x)).mpr (List.mem_append_right _ hx)
  simp only [aboveLetters_append, aboveLetters_fixed b _ hE, aboveLetters_fixed b _ hS]

theorem map_middleHighs_mem (n b k l : ℕ) (w : List ℕ) (hl : b + k + l < n)
    (hw : ∀ x, x ∈ w ↔ x < n ∧ x ≠ b) :
    ∀ x, x ∈ w.map (moveMiddleHighs b k l) ↔ x < n ∧ x ≠ b := by
  intro x
  have hflip : b + l + k < n := by omega
  have hfix (a c : ℕ) : moveMiddleHighs b a c b = b := by simp [moveMiddleHighs]
  constructor
  · intro hm
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
    have ⟨hr,hne⟩ := (hw y).mp hy
    refine ⟨(moveMiddleHighs_range n b k l y hl).mpr hr, ?_⟩
    intro h
    apply hne
    exact moveMiddleHighs_injective b k l (h.trans (hfix k l).symm)
  · rintro ⟨hr,hne⟩
    apply List.mem_map.mpr
    refine ⟨moveMiddleHighs b l k x, (hw _).mpr ⟨
      (moveMiddleHighs_range n b l k x hflip).mpr hr, ?_⟩, moveMiddleHighs_inverse b l k x⟩
    intro h
    apply hne
    exact moveMiddleHighs_injective b l k (h.trans (hfix l k).symm)

theorem moveMiddleHighs_word_nodup {b k l : ℕ} {w : List ℕ} (hw : w.Nodup) :
    (w.map (moveMiddleHighs b k l)).Nodup :=
  hw.map (moveMiddleHighs_injective b k l)

theorem ordinary_trace_exchange (b k l : ℕ) (u w : List ℕ)
    (hU : preservesOrderOn (moveMiddleHighs b k l) u)
    (hW : preservesOrderOn (moveMiddleHighs b k l) w) :
    let f := moveMiddleHighs b k l
    ordinaryTrace (u.map f) [] =
      (((ordinaryTrace u []).1).map f, ((ordinaryTrace u []).2).map f) ∧
    ordinaryOutput (w.map f) [] = (ordinaryOutput w []).map f ∧
    aboveLetters b (ordinaryOutput (w.map f) []) =
      (aboveLetters b (ordinaryOutput w [])).map f := by
  dsimp
  have hU' := ordinary_trace_map (moveMiddleHighs b k l) u [] (by simpa using hU)
  have hW' := ordinary_output_map (moveMiddleHighs b k l) w hW
  exact ⟨hU', hW', hW' ▸ aboveLetters_map_middleHighs b k l (ordinaryOutput w [])⟩

theorem order_from_output (f : ℕ → ℕ) (u w : List ℕ)
    (h : u.Perm w) (ho : preservesOrderOn f w) : preservesOrderOn f u := by
  intro x hx y hy
  exact ho x (h.mem_iff.mp hx) y (h.mem_iff.mp hy)

theorem ordinary_preserves_sort_after_map (f : ℕ → ℕ) (w : List ℕ)
    (h : preservesOrderOn f w) (hs : (ordinaryOutput w []).Pairwise (· > ·)) :
    (ordinaryOutput (w.map f) []).Pairwise (· > ·) :=
  (ordinary_sortable_map_iff f w h).mpr hs

-- Use inverse relabelings for the classes with a fixed first letter.

private theorem high_prefix_order (b k l : ℕ) (u : List ℕ)
    (hE : ∀ x ∈ (ordinaryTrace u []).1, b + k + l < x)
    (hS : ∀ x ∈ (ordinaryTrace u []).2, b < x ∧ x ≤ b + k) :
    preservesOrderOn (moveMiddleHighs b k l) u := by
  have hp : u.Perm (ordinaryOutput u []) := by simpa using ordinary_trace_perm u []
  apply order_from_output _ _ _ hp (moveMiddleHighs_preservesOuter b k l _ ?_)
  intro x hx
  rw [ordinary_trace_output_append, List.mem_append] at hx
  exact hx.elim (fun h => Or.inr (hE x h)) (fun h => Or.inl (hS x h))

private theorem after_prefix_order (b k l : ℕ) (w : List ℕ)
    (hM : ∀ x ∈ aboveLetters b (ordinaryOutput w []), b + k < x ∧ x ≤ b + k + l) :
    preservesOrderOn (moveMiddleHighs b k l) w := by
  have hp : w.Perm (ordinaryOutput w []) := by simpa using ordinary_trace_perm w []
  apply order_from_output _ _ _ hp (moveMiddleHighs_preservesInner b k l _ ?_)
  intro x hx
  by_cases h : b < x
  · exact Or.inr (hM x ((aboveLetters_mem b x _).mpr ⟨hx,h⟩))
  · exact Or.inl (Nat.le_of_not_gt h)

private theorem mapped_cut_conditions (b k l : ℕ) (u w : List ℕ)
    (hU : ∀ x ∈ u, b < x)
    (hW : w ≠ [] → ∃ x xs, w = x :: xs ∧ x < b) :
    let f := moveMiddleHighs b k l
    (∀ x ∈ u.map f, b < x) ∧
      (w.map f ≠ [] → ∃ x xs, w.map f = x :: xs ∧ x < b) := by
  dsimp
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact (moveMiddleHighs_same_side b k l y).mpr (hU y hy)
  · intro hn
    obtain ⟨x,xs,rfl,hx⟩ := hW (by simpa using hn)
    have he : moveMiddleHighs b k l x = x := by
      have h1 : ¬ (b < x ∧ x ≤ b + k) := by omega
      have h2 : ¬ (b + k < x ∧ x ≤ b + k + l) := by omega
      simp [moveMiddleHighs, h1, h2]
    exact ⟨x, xs.map (moveMiddleHighs b k l), by simp [he], hx⟩

theorem central_relabels_to_ordinary (n b : ℕ) (u w : List ℕ)
    (hU : ∀ x ∈ u, b < x) (hW : w ≠ [] → ∃ x xs, w = x :: xs ∧ x < b)
    (hn : (u ++ w).Nodup) (hw : ∀ x, x ∈ u ++ w ↔ x < n ∧ x ≠ b) (hb : b < n)
    (hsort : zhaoHasTriple false false zhaoOrder231 (zhaoRightGreedyStack (b :: (u ++ w)) []) = false) :
    let s := (ordinaryTrace u []).2
    let m := aboveLetters b (ordinaryOutput w [])
    let f := moveMiddleHighs b s.length m.length
    ordinarySortable ((u ++ w).map f) ∧ preservesOrderOn f u ∧ preservesOrderOn f w ∧
      b + s.length + m.length < n := by
  dsimp
  let e := (ordinaryTrace u []).1
  let s := (ordinaryTrace u []).2
  let m := aboveLetters b (ordinaryOutput w [])
  let f := moveMiddleHighs b s.length m.length
  obtain ⟨hLast, hGroups⟩ := (central_sorted_split b u w hU hW hn).mp hsort
  have ⟨hBounds, hE, hS, hM⟩ := central_mem_high_or_low n b u w hU hw hb hGroups
  have hU' : preservesOrderOn f u := high_prefix_order b s.length m.length u hE hS
  have hW' : preservesOrderOn f w := after_prefix_order b s.length m.length w hM
  obtain ⟨hUmap, hWmap⟩ := mapped_cut_conditions b s.length m.length u w hU hW
  obtain ⟨hTrace, _, hMiddle⟩ := ordinary_trace_exchange b s.length m.length u w hU' hW'
  change ordinarySortable ((u ++ w).map f) ∧ _ ∧ _ ∧ _
  refine ⟨?_, hU', hW', ?_⟩
  · rw [List.map_append]
    apply (ordinary_sorted_split b (u.map f) (w.map f) hUmap hWmap).mpr
    refine ⟨ordinary_preserves_sort_after_map f w hW' hLast, ?_⟩
    rw [ordinary_trace_output_append, hTrace, hMiddle]
    exact middleHighs_reorders b s.length m.length e m s hE hM hS hGroups
  · change b + s.length + m.length < n
    change s.length + m.length + b < n at hBounds
    omega


private theorem upper_prefix_order (b k l : ℕ) (u : List ℕ)
    (hE : ∀ x ∈ (ordinaryTrace u []).1, b + k + l < x)
    (hS : ∀ x ∈ (ordinaryTrace u []).2, b + k < x ∧ x ≤ b + k + l) :
    preservesOrderOn (moveMiddleHighs b k l) u := by
  have hp : u.Perm (ordinaryOutput u []) := by simpa using ordinary_trace_perm u []
  have hu : ∀ x ∈ ordinaryOutput u [], (b + k < x ∧ x ≤ b + k + l) ∨ b + k + l < x := by
    intro x hx
    rw [ordinary_trace_output_append, List.mem_append] at hx
    exact hx.elim (fun h => Or.inr (hE x h)) (fun h => Or.inl (hS x h))
  apply order_from_output _ _ _ hp
  intro x hx y hy
  rcases hu x hx with hx | hx <;> rcases hu y hy with hy | hy <;>
    unfold moveMiddleHighs <;> split_ifs <;> omega

private theorem lower_tail_order (b k l : ℕ) (w : List ℕ)
    (hM : ∀ x ∈ aboveLetters b (ordinaryOutput w []), b < x ∧ x ≤ b + k) :
    preservesOrderOn (moveMiddleHighs b k l) w := by
  have hp : w.Perm (ordinaryOutput w []) := by simpa using ordinary_trace_perm w []
  have hw : ∀ x ∈ ordinaryOutput w [], x ≤ b ∨ (b < x ∧ x ≤ b + k) := by
    intro x hx
    by_cases h : b < x
    · exact Or.inr (hM x ((aboveLetters_mem b x _).mpr ⟨hx,h⟩))
    · exact Or.inl (Nat.le_of_not_gt h)
  apply order_from_output _ _ _ hp
  intro x hx y hy
  rcases hw x hx with hx | hx <;> rcases hw y hy with hy | hy <;>
    unfold moveMiddleHighs <;> split_ifs <;> omega

theorem ordinary_relabels_to_central (n b : ℕ) (u w : List ℕ)
    (hU : ∀ x ∈ u, b < x) (hW : w ≠ [] → ∃ x xs, w = x :: xs ∧ x < b)
    (hn : (u ++ w).Nodup) (hw : ∀ x, x ∈ u ++ w ↔ x < n ∧ x ≠ b) (hb : b < n)
    (hsort : ordinarySortable (u ++ w)) :
    let s := (ordinaryTrace u []).2
    let m := aboveLetters b (ordinaryOutput w [])
    let f := moveMiddleHighs b m.length s.length
    zhaoHasTriple false false zhaoOrder231
        (zhaoRightGreedyStack (b :: ((u ++ w).map f)) []) = false ∧
      preservesOrderOn f u ∧ preservesOrderOn f w ∧ b + m.length + s.length < n := by
  dsimp
  let e := (ordinaryTrace u []).1
  let s := (ordinaryTrace u []).2
  let m := aboveLetters b (ordinaryOutput w [])
  let f := moveMiddleHighs b m.length s.length
  obtain ⟨hLast, hGroups⟩ := (ordinary_sorted_split b u w hU hW).mp hsort
  rw [ordinary_trace_output_append] at hGroups
  obtain ⟨_, _, hm, _⟩ := central_high_blocks n b u w hU hw
  obtain ⟨hBounds, hE, hS, hM⟩ := central_rank_intervals n b e s m hb hGroups hm
  have hU' : preservesOrderOn f u := upper_prefix_order b m.length s.length u hE hS
  have hW' : preservesOrderOn f w := lower_tail_order b m.length s.length w hM
  obtain ⟨hUmap, hWmap⟩ := mapped_cut_conditions b m.length s.length u w hU hW
  obtain ⟨hTrace, _, hMiddle⟩ := ordinary_trace_exchange b m.length s.length u w hU' hW'
  change zhaoHasTriple false false zhaoOrder231
      (zhaoRightGreedyStack (b :: ((u ++ w).map f)) []) = false ∧ _ ∧ _ ∧ _
  refine ⟨?_, hU', hW', hBounds⟩
  have hn' : (u.map f ++ w.map f).Nodup := by
    rw [← List.map_append]
    exact moveMiddleHighs_word_nodup hn
  rw [List.map_append]
  apply (central_sorted_split b (u.map f) (w.map f) hUmap hWmap hn').mpr
  refine ⟨ordinary_preserves_sort_after_map f w hW' hLast, ?_⟩
  rw [hTrace, hMiddle]
  exact middleHighs_reorders b m.length s.length e s m hE hS hM hGroups


def centralSavedLength (b : ℕ) (w : List ℕ) : ℕ :=
  (ordinaryTrace (centralHighPrefix b w) []).2.length

def centralMiddleLength (b : ℕ) (w : List ℕ) : ℕ :=
  (aboveLetters b (ordinaryOutput (centralAfterHighPrefix b w) [])).length

def centralToOrdinary (b : ℕ) (w : List ℕ) : List ℕ :=
  w.map (moveMiddleHighs b (centralSavedLength b w) (centralMiddleLength b w))

def ordinaryToCentral (b : ℕ) (w : List ℕ) : List ℕ :=
  w.map (moveMiddleHighs b (centralMiddleLength b w) (centralSavedLength b w))

theorem central_lengths_after_map (b k l : ℕ) (w : List ℕ)
    (hU : preservesOrderOn (moveMiddleHighs b k l) (centralHighPrefix b w))
    (hW : preservesOrderOn (moveMiddleHighs b k l) (centralAfterHighPrefix b w)) :
    let f := moveMiddleHighs b k l
    centralSavedLength b (w.map f) = centralSavedLength b w ∧
      centralMiddleLength b (w.map f) = centralMiddleLength b w := by
  dsimp
  obtain ⟨hPrefix, hSuffix⟩ := central_cut_map b k l w
  obtain ⟨hTrace, _, hMiddle⟩ := ordinary_trace_exchange b k l
    (centralHighPrefix b w) (centralAfterHighPrefix b w) hU hW
  simp [centralSavedLength, centralMiddleLength, hPrefix, hSuffix, hTrace, hMiddle]

def centralAccepts (b : ℕ) (w : List ℕ) : Prop :=
  zhaoHasTriple false false zhaoOrder231 (zhaoRightGreedyStack (b :: w) []) = false

theorem central_forward (n b : ℕ) (w : List ℕ)
    (hb : b < n) (hn : w.Nodup) (hw : ∀ x, x ∈ w ↔ x < n ∧ x ≠ b)
    (h : centralAccepts b w) :
    ordinarySortable (centralToOrdinary b w) ∧
      (centralToOrdinary b w).Nodup ∧
      (∀ x, x ∈ centralToOrdinary b w ↔ x < n ∧ x ≠ b) ∧
      ordinaryToCentral b (centralToOrdinary b w) = w := by
  let u := centralHighPrefix b w
  let a := centralAfterHighPrefix b w
  have hcut : u ++ a = w := central_cut_append b w
  have hbnot : b ∉ w := fun h => (hw b).mp h |>.2 rfl
  have h0 := central_relabels_to_ordinary n b u a
    (central_cut_high b w) (central_cut_low b w hbnot)
    (hcut ▸ hn) (hcut ▸ hw) hb (hcut ▸ h)
  let k := centralSavedLength b w
  let l := centralMiddleLength b w
  change ordinarySortable ((u ++ a).map (moveMiddleHighs b k l)) ∧
    preservesOrderOn (moveMiddleHighs b k l) u ∧
    preservesOrderOn (moveMiddleHighs b k l) a ∧ b + k + l < n at h0
  rw [hcut] at h0
  have ⟨hs, hu, ha, hr⟩ := h0
  have ⟨hlenS, hlenM⟩ := central_lengths_after_map b k l w hu ha
  refine ⟨hs, moveMiddleHighs_word_nodup hn, map_middleHighs_mem n b k l w hr hw, ?_⟩
  change (w.map (moveMiddleHighs b k l)).map
    (moveMiddleHighs b (centralMiddleLength b (w.map (moveMiddleHighs b k l)))
      (centralSavedLength b (w.map (moveMiddleHighs b k l)))) = w
  rw [hlenS, hlenM, List.map_map]
  have he : moveMiddleHighs b l k ∘ moveMiddleHighs b k l = id := by
    funext x
    exact moveMiddleHighs_inverse b k l x
  change w.map (moveMiddleHighs b l k ∘ moveMiddleHighs b k l) = w
  simp [he]

theorem central_backward (n b : ℕ) (w : List ℕ)
    (hb : b < n) (hn : w.Nodup) (hw : ∀ x, x ∈ w ↔ x < n ∧ x ≠ b)
    (h : ordinarySortable w) :
    centralAccepts b (ordinaryToCentral b w) ∧
      (ordinaryToCentral b w).Nodup ∧
      (∀ x, x ∈ ordinaryToCentral b w ↔ x < n ∧ x ≠ b) ∧
      centralToOrdinary b (ordinaryToCentral b w) = w := by
  let u := centralHighPrefix b w
  let a := centralAfterHighPrefix b w
  have hcut : u ++ a = w := central_cut_append b w
  have hbnot : b ∉ w := fun h => (hw b).mp h |>.2 rfl
  have h0 := ordinary_relabels_to_central n b u a
    (central_cut_high b w) (central_cut_low b w hbnot)
    (hcut ▸ hn) (hcut ▸ hw) hb (hcut ▸ h)
  let k := centralMiddleLength b w
  let l := centralSavedLength b w
  change centralAccepts b ((u ++ a).map (moveMiddleHighs b k l)) ∧
    preservesOrderOn (moveMiddleHighs b k l) u ∧
    preservesOrderOn (moveMiddleHighs b k l) a ∧ b + k + l < n at h0
  rw [hcut] at h0
  have ⟨hs, hu, ha, hr⟩ := h0
  have ⟨hlenS, hlenM⟩ := central_lengths_after_map b k l w hu ha
  refine ⟨hs, moveMiddleHighs_word_nodup hn, map_middleHighs_mem n b k l w hr hw, ?_⟩
  change (w.map (moveMiddleHighs b k l)).map
    (moveMiddleHighs b (centralSavedLength b (w.map (moveMiddleHighs b k l)))
      (centralMiddleLength b (w.map (moveMiddleHighs b k l)))) = w
  rw [hlenS, hlenM, List.map_map]
  have he : moveMiddleHighs b l k ∘ moveMiddleHighs b k l = id := by
    funext x
    exact moveMiddleHighs_inverse b k l x
  change w.map (moveMiddleHighs b l k ∘ moveMiddleHighs b k l) = w
  simp [he]

-- Count the fixed-first-letter classes and sum over all first letters.

noncomputable def centralTailWords (n b : ℕ) : Finset (List ℕ) := by
  classical
  exact (wordsOn ((Finset.range n).erase b)).filter (centralAccepts b)

theorem mem_centralTailWords (n b : ℕ) (w : List ℕ) :
    w ∈ centralTailWords n b ↔ w.Nodup ∧
      (∀ x, x ∈ w ↔ x < n ∧ x ≠ b) ∧ centralAccepts b w := by
  classical
  rw [centralTailWords, Finset.mem_filter, mem_wordsOn]
  have he : w.toFinset = (Finset.range n).erase b ↔ (∀ x, x ∈ w ↔ x < n ∧ x ≠ b) := by
    rw [Finset.ext_iff]
    simp only [List.mem_toFinset, Finset.mem_erase, Finset.mem_range, and_comm]
  rw [he, and_assoc]

private theorem mem_ordinaryTailWords (n b : ℕ) (w : List ℕ) :
    w ∈ ordinaryWords ((Finset.range n).erase b) ↔ w.Nodup ∧
      (∀ x, x ∈ w ↔ x < n ∧ x ≠ b) ∧ ordinarySortable w := by
  rw [mem_ordinaryWords]
  have he : w.toFinset = (Finset.range n).erase b ↔ (∀ x, x ∈ w ↔ x < n ∧ x ≠ b) := by
    rw [Finset.ext_iff]
    simp only [List.mem_toFinset, Finset.mem_erase, Finset.mem_range, and_comm]
  rw [he]

theorem central_tail_card (n b : ℕ) (hb : b < n) :
    (centralTailWords n b).card = catalan (n - 1) := by
  classical
  calc
    _ = (ordinaryWords ((Finset.range n).erase b)).card := by
      refine Finset.card_nbij' (centralToOrdinary b) (ordinaryToCentral b) ?_ ?_ ?_ ?_
      · intro w hw
        obtain ⟨hn, hm, hs⟩ := (mem_centralTailWords n b w).mp hw
        obtain ⟨ht, hN, hM, _⟩ := central_forward n b w hb hn hm hs
        exact (mem_ordinaryTailWords n b _).mpr ⟨hN,hM,ht⟩
      · intro w hw
        obtain ⟨hn, hm, hs⟩ := (mem_ordinaryTailWords n b w).mp hw
        obtain ⟨ht, hN, hM, _⟩ := central_backward n b w hb hn hm hs
        exact (mem_centralTailWords n b _).mpr ⟨hN,hM,ht⟩
      · intro w hw
        obtain ⟨hn, hm, hs⟩ := (mem_centralTailWords n b w).mp hw
        exact (central_forward n b w hb hn hm hs).2.2.2
      · intro w hw
        obtain ⟨hn, hm, hs⟩ := (mem_ordinaryTailWords n b w).mp hw
        exact (central_backward n b w hb hn hm hs).2.2.2
    _ = catalan (n - 1) := by
      rw [ordinary_catalan, Finset.card_erase_of_mem (Finset.mem_range.mpr hb), Finset.card_range]

noncomputable def centralWords (n : ℕ) : Finset (List ℕ) :=
  (wordsOn (Finset.range n)).filter fun w =>
    zhaoHasTriple false false zhaoOrder231 (zhaoRightGreedyStack w []) = false

theorem mem_centralWords (n : ℕ) (w : List ℕ) :
    w ∈ centralWords n ↔ w.Nodup ∧ (∀ x, x ∈ w ↔ x < n) ∧
      zhaoHasTriple false false zhaoOrder231 (zhaoRightGreedyStack w []) = false := by
  rw [centralWords, Finset.mem_filter, mem_wordsOn]
  have he : w.toFinset = Finset.range n ↔ (∀ x, x ∈ w ↔ x < n) := by
    rw [Finset.ext_iff]
    simp only [List.mem_toFinset, Finset.mem_range]
  rw [he, and_assoc]

private def prependLetter (b : ℕ) : List ℕ ↪ List ℕ :=
  ⟨List.cons b, fun _ _ h => (List.cons.inj h).2⟩

private noncomputable def centralWordsStarting (n b : ℕ) : Finset (List ℕ) :=
  (centralTailWords n b).map (prependLetter b)

private theorem centralWordSplit (n : ℕ) (hn : 1 ≤ n) :
    centralWords n = (Finset.range n).biUnion (centralWordsStarting n) := by
  classical
  ext w
  rw [mem_centralWords, Finset.mem_biUnion]
  cases w with
  | nil =>
    simp only [List.mem_nil_iff, false_iff, List.nodup_nil, true_and]
    refine ⟨?_,?_⟩
    · intro h
      exact False.elim ((h.1 0) (by omega))
    · rintro ⟨b, _, hf⟩
      obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hf
      change b :: v = [] at hv
      contradiction
  | cons b v =>
    constructor
    · rintro ⟨hN, hm, hs⟩
      have hbn : b < n := (hm b).mp (by simp)
      have ⟨hnot, hd⟩ := List.nodup_cons.mp hN
      refine ⟨b, Finset.mem_range.mpr hbn, Finset.mem_map.mpr ⟨v, ?_, rfl⟩⟩
      apply (mem_centralTailWords n b v).mpr
      refine ⟨hd, ?_, hs⟩
      intro x
      constructor
      · intro hx
        exact ⟨(hm x).mp (List.mem_cons_of_mem _ hx), fun h => hnot (h ▸ hx)⟩
      · rintro ⟨hx, hne⟩
        exact (List.mem_cons.mp ((hm x).mpr hx)).resolve_left hne
    · rintro ⟨x, hx, hf⟩
      obtain ⟨u, hu, he⟩ := Finset.mem_map.mp hf
      change x :: u = b :: v at he
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      obtain ⟨hd, hm, hs⟩ := (mem_centralTailWords n x u).mp hu
      refine ⟨List.nodup_cons.mpr ⟨fun hb => ((hm x).mp hb).2 rfl, hd⟩, ?_, hs⟩
      intro a
      rw [List.mem_cons, hm]
      have hxn := Finset.mem_range.mp hx
      constructor
      · rintro (rfl | ⟨ha, _⟩)
        · exact hxn
        · exact ha
      · intro ha
        by_cases hax : a = x
        · exact Or.inl hax
        · exact Or.inr ⟨ha,hax⟩

theorem centralWords_card (n : ℕ) (hn : 1 ≤ n) :
    (centralWords n).card = Nat.choose (2 * n - 2) (n - 1) := by
  classical
  rw [centralWordSplit n hn, Finset.card_biUnion]
  · have he : ∀ b ∈ Finset.range n, (centralWordsStarting n b).card = catalan (n - 1) := by
      intro b hb
      rw [centralWordsStarting, Finset.card_map, central_tail_card n b (Finset.mem_range.mp hb)]
    rw [Finset.sum_congr rfl he]
    have hn' : n - 1 + 1 = n := by omega
    have ht : 2 * (n - 1) = 2 * n - 2 := by omega
    simpa [Nat.centralBinom, hn', ht] using succ_mul_catalan_eq_centralBinom (n - 1)
  · intro b _ c _ hne
    apply Finset.disjoint_left.mpr
    intro w hB hC
    obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hB
    obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hC
    exact hne (List.cons.inj (show b :: u = c :: v from hu.trans hv.symm)).1

-- Pass from words to the target's permutations of Fin n.

private def permWord (n : ℕ) (τ : Equiv.Perm (Fin n)) : List ℕ :=
  (List.finRange n).map (fun i => (τ i).val)

private theorem perm_word_mem (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    permWord n τ ∈ wordsOn (Finset.range n) := by
  apply (mem_wordsOn _ _).mpr
  refine ⟨(List.nodup_finRange n).map (Fin.val_injective.comp τ.injective),?_⟩
  ext x
  simp only [permWord,List.mem_toFinset,List.mem_map,Finset.mem_range]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact (τ i).isLt
  · intro hx
    exact ⟨τ.symm ⟨x,hx⟩,List.mem_finRange _,by simp⟩

private theorem perm_word_get (n : ℕ) (τ : Equiv.Perm (Fin n)) (i : Fin n)
    (hi : i.val < (permWord n τ).length) :
    (permWord n τ)[i.val] = (τ i).val := by
  simp only [permWord,List.getElem_map,List.getElem_finRange]
  rfl

private theorem perm_word_injective (n : ℕ) : Function.Injective (permWord n) := by
  intro τ σ h
  ext i
  have ht : i.val < (permWord n τ).length := by simp [permWord]
  have hs : i.val < (permWord n σ).length := by simp [permWord]
  have he := List.getElem_of_eq h ht
  rw [perm_word_get n τ i ht,perm_word_get n σ i hs] at he
  exact he

private theorem perm_word_surjective_on (n : ℕ) (w : List ℕ)
    (hw : w ∈ wordsOn (Finset.range n)) : ∃ τ, permWord n τ = w := by
  obtain ⟨hnd,he⟩ := (mem_wordsOn _ _).mp hw
  have hlen : w.length = n := by rw [← List.toFinset_card_of_nodup hnd,he,Finset.card_range]
  have bound (i : Fin n) : w.get (Fin.cast hlen.symm i) < n := by
    apply Finset.mem_range.mp
    exact he ▸ List.mem_toFinset.mpr (List.get_mem _ _)
  let fn : Fin n → Fin n := fun i => ⟨w.get (Fin.cast hlen.symm i),bound i⟩
  have hinj : Function.Injective fn := by
    intro i j heq
    apply Fin.ext
    have hl : w.get (Fin.cast hlen.symm i) = w.get (Fin.cast hlen.symm j) :=
      congrArg Fin.val heq
    exact congrArg (fun t : Fin w.length => t.val) (hnd.injective_get hl)
  let τ := Equiv.ofBijective fn ⟨hinj,Finite.injective_iff_surjective.mp hinj⟩
  refine ⟨τ,List.ext_getElem (by simp [permWord,hlen]) ?_⟩
  intro i hi hi'
  let j : Fin n := ⟨i,by omega⟩
  change (permWord n τ)[j.val] = w[i]
  rw [perm_word_get n τ j hi]
  rfl

private theorem zhao_count_eq_word_count (n : ℕ) :
    (zhaoTableFourSortingClass n).card = (centralWords n).card := by
  unfold zhaoTableFourSortingClass centralWords
  refine Finset.card_bij (fun τ _ => permWord n τ) ?_ ?_ ?_
  · intro τ h
    exact Finset.mem_filter.mpr ⟨perm_word_mem n τ,(Finset.mem_filter.mp h).2⟩
  · intro τ _ σ _ h
    exact perm_word_injective n h
  · intro w hw
    obtain ⟨hw,hs⟩ := Finset.mem_filter.mp hw
    obtain ⟨τ,rfl⟩ := perm_word_surjective_on n w hw
    exact ⟨τ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,rfl⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  rw [zhao_count_eq_word_count]
  exact centralWords_card n hn
