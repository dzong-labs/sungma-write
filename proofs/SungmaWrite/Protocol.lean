/-!
# The latest revision waits for writes under way

The protocol of Sungma's note "The latest revision waits for writes under way", as a
transition system, and the parts of P4, P5 and P6 of
`docs/write-assume-guarantee.md` it gives.

Revisions and actual time are `Int`, so that "just below" is never truncated.

A request that has been sent stays in the state for good, and the step that acts on it
takes nothing away. So it may be acted on late, out of order, many times or never.
-/

namespace SungmaWrite

/-- The rules that can be turned off. `Rules.all` is the protocol.
Turning one off gives a variant that `ProtocolCases.lean` shows to go wrong. -/
structure Rules where
  /-- An id is asked for only once, so no two processes ever have the same one. -/
  idsUnique : Bool := true
  /-- Joining is stored only for an id that was never on the list. -/
  removalForGood : Bool := true
  /-- The raiser reads the clock before the list of writers. -/
  raiserClockFirst : Bool := true
  /-- A writer reads the clock before its list under way. -/
  writerClockFirst : Bool := true
  /-- A try is made under the id the write was stamped under. -/
  keepsStampedId : Bool := true
  /-- The condition on the list of writers is part of the storing transaction. -/
  checkInStore : Bool := true
  /-- A refusal for a reason that can pass settles nothing. -/
  passingSettlesNothing : Bool := true
  /-- Raising compares and writes in one step. -/
  raiseAtomic : Bool := true

def Rules.all : Rules := {}

structure Write where
  /-- Tells apart writes that share a writer and a revision. -/
  name : Nat
  /-- The id its writer had when it stamped it. -/
  id : Nat
  rev : Int
  deriving DecidableEq

/-- What a process keeps in memory. -/
structure Process where
  /-- The id it knows it joined under. -/
  id : Option Nat := none
  /-- Its list under way. -/
  under : List Write := []
  /-- The `earliest` read for the closed number being worked out. -/
  clock : Option Int := none
  /-- The list under way as read for that number. -/
  listed : Option (List Write) := none
  /-- The `earliest` read for the raise being worked out. -/
  raiseClock : Option Int := none
  /-- The list of writers as read for that raise. -/
  raiseList : Option (List Nat) := none

structure State where
  now : Int
  latest : Int
  /-- The list of writers. -/
  places : List Nat := []
  /-- Every id that was ever on the list. -/
  used : List Nat := []
  /-- Requests to join: the process, its new id and its first number. -/
  joins : List (Nat × Nat × Int) := []
  /-- Every closed number stored or published: the writer's id and the number. -/
  numbers : List (Nat × Int) := []
  stamped : List Write := []
  /-- Tries sent: the write, and the id its condition names. -/
  tries : List (Write × Nat) := []
  stored : List Write := []
  /-- Writes the store can never accept from now on, whatever the list holds: the
  namespace version moved on, the write id was aborted, or the write is too large. -/
  barred : List Write := []
  /-- Writes a try of which was refused for a reason that never changes back. -/
  refusedForGood : List Write := []
  /-- Writes a try of which was refused for a reason that can pass. -/
  refusedForNow : List Write := []
  /-- Requests to raise the latest revision. -/
  raises : List Int := []
  /-- Raises that compared and have not written. Used only without `raiseAtomic`. -/
  compared : List Int := []
  acked : List Write := []
  proc : Nat → Process := fun _ => {}

def upd (f : Nat → Process) (p : Nat) (v : Process) : Nat → Process :=
  fun q => if q = p then v else f q

/-- One atomic step. No step is ever forced, so a process may stop anywhere. -/
inductive Step (r : Rules) (s : State) : State → Prop where
  | tick (t : Int) : s.now ≤ t → Step r s { s with now := t }
  /-- A process reads its clock and sends a request to join under a new id. -/
  | askJoin (p i : Nat) (earliest : Int) :
      earliest ≤ s.now → (r.idsUnique = true → ∀ j ∈ s.joins, j.2.1 ≠ i) →
      Step r s { s with joins := (p, i, earliest - 1) :: s.joins }
  /-- The store puts the place and the first number on, together. -/
  | join (p i : Nat) (n : Int) :
      (p, i, n) ∈ s.joins → i ∉ s.places → (r.removalForGood = true → i ∉ s.used) →
      Step r s { s with places := i :: s.places, used := i :: s.used,
                        numbers := (i, n) :: s.numbers }
  | learnJoined (p i : Nat) (n : Int) :
      (p, i, n) ∈ s.joins → i ∈ s.used →
      Step r s { s with proc := upd s.proc p { s.proc p with id := some i } }
  /-- Anyone removes any writer, at any time, for any reason. -/
  | remove (i : Nat) : Step r s { s with places := s.places.filter (· ≠ i) }
  /-- Stamping a write and putting it on the list under way. -/
  | stamp (p i name : Nat) (latest : Int) :
      (s.proc p).id = some i → s.now ≤ latest →
      (∀ w ∈ s.stamped, w.name ≠ name) →
      Step r s { s with
        stamped := ⟨name, i, latest⟩ :: s.stamped,
        proc := upd s.proc p { s.proc p with under := ⟨name, i, latest⟩ :: (s.proc p).under } }
  | send (p i : Nat) (w : Write) :
      w ∈ (s.proc p).under →
      (r.keepsStampedId = true → i = w.id) →
      (r.keepsStampedId = false → (s.proc p).id = some i) →
      (r.checkInStore = false → i ∈ s.places) →
      Step r s { s with tries := (w, i) :: s.tries }
  | store (w : Write) (i : Nat) :
      (w, i) ∈ s.tries → w ∉ s.barred → (r.checkInStore = true → i ∈ s.places) →
      Step r s { s with stored := w :: s.stored }
  | bar (w : Write) : Step r s { s with barred := w :: s.barred }
  | refuseForGood (w : Write) (i : Nat) :
      (w, i) ∈ s.tries → (r.checkInStore = true ∧ i ∉ s.places) ∨ w ∈ s.barred →
      Step r s { s with refusedForGood := w :: s.refusedForGood }
  /-- A conflict, a store that is too busy, or the like. -/
  | refuseForNow (w : Write) (i : Nat) :
      (w, i) ∈ s.tries → Step r s { s with refusedForNow := w :: s.refusedForNow }
  /-- A write leaves the list under way. That it is stored is the store's answer or a
  consistent read's, and either stays true. -/
  | settle (p : Nat) (w : Write) :
      w ∈ (s.proc p).under →
      w ∈ s.stored ∨ w ∈ s.refusedForGood ∨
        (r.passingSettlesNothing = false ∧ w ∈ s.refusedForNow) →
      Step r s { s with
        proc := upd s.proc p { s.proc p with under := (s.proc p).under.filter (· ≠ w) } }
  /-- The first read of a closed number: the clock. -/
  | readClock (p : Nat) (earliest : Int) :
      earliest ≤ s.now →
      Step r s { s with proc := upd s.proc p { s.proc p with
        clock := some earliest,
        listed := if r.writerClockFirst then none else (s.proc p).listed } }
  /-- The second read: the list under way. -/
  | readUnder (p : Nat) :
      Step r s { s with proc := upd s.proc p { s.proc p with listed := some (s.proc p).under } }
  /-- The closed number is stored or published. -/
  | publish (p i : Nat) (n earliest : Int) (listed : List Write) :
      (s.proc p).id = some i → (s.proc p).clock = some earliest →
      (s.proc p).listed = some listed → n < earliest → (∀ w ∈ listed, n < w.rev) →
      Step r s { s with numbers := (i, n) :: s.numbers }
  | raiseReadClock (p : Nat) (earliest : Int) :
      earliest ≤ s.now →
      Step r s { s with proc := upd s.proc p { s.proc p with
        raiseClock := some earliest,
        raiseList := if r.raiserClockFirst then none else (s.proc p).raiseList } }
  | raiseReadList (p : Nat) :
      Step r s { s with proc := upd s.proc p { s.proc p with raiseList := some s.places } }
  /-- The raiser takes a number of each writer on the list, however old, and asks to
  raise to no more than the lowest of them and less than its `earliest`. -/
  | askRaise (p : Nat) (n earliest : Int) (list : List Nat) :
      (s.proc p).raiseClock = some earliest → (s.proc p).raiseList = some list →
      n < earliest → (∀ i ∈ list, ∃ m ∈ s.numbers, m.1 = i ∧ n ≤ m.2) →
      Step r s { s with raises := n :: s.raises }
  /-- The store raises the latest revision, on condition that it is lower. -/
  | raise (n : Int) :
      r.raiseAtomic = true → n ∈ s.raises → s.latest < n → Step r s { s with latest := n }
  | raiseCompare (n : Int) :
      r.raiseAtomic = false → n ∈ s.raises → s.latest < n →
      Step r s { s with compared := n :: s.compared }
  | raiseWrite (n : Int) :
      r.raiseAtomic = false → n ∈ s.compared → Step r s { s with latest := n }
  | ack (w : Write) :
      w ∈ s.stored → w.rev ≤ s.latest → Step r s { s with acked := w :: s.acked }

/-- No writers, no writes, and a latest revision behind actual time. -/
def initial (now latest : Int) : State := { now, latest }

inductive Reachable (r : Rules) : State → Prop where
  | init (now latest : Int) : latest < now → Reachable r (initial now latest)
  | step {s s'} : Reachable r s → Step r s s' → Reachable r s'

inductive Steps (r : Rules) (s : State) : State → Prop where
  | refl : Steps r s s
  | step {s' s''} : Steps r s s' → Step r s' s'' → Steps r s s''

theorem Reachable.steps {r s s'} (h : Reachable r s) (t : Steps r s s') : Reachable r s' := by
  induction t with
  | refl => exact h
  | step _ st ih => exact ih.step st

/-! ## The invariant -/

/-- No try of `w` can change what is stored from now on. -/
def Over (s : State) (w : Write) : Prop := w ∈ s.stored ∨ w ∈ s.barred ∨ w.id ∉ s.places

/-- No write will be stored at or before `n`, stamped already or not. -/
def Closed (s : State) (n : Int) : Prop :=
  n < s.now ∧ ∀ w ∈ s.stamped, w.rev ≤ n → Over s w

/-- What the invariant says of process `p`, holding `v`. -/
structure ProcInv (s : State) (p : Nat) (v : Process) : Prop where
  own_id : ∀ i, v.id = some i → i ∈ s.used ∧ ∃ n, (p, i, n) ∈ s.joins
  under_stamped : ∀ w ∈ v.under, w ∈ s.stamped
  clock_past : ∀ e, v.clock = some e → e ≤ s.now
  listed : ∀ e l, v.clock = some e → v.listed = some l →
    ∀ w ∈ s.stamped, (∃ n, (p, w.id, n) ∈ s.joins) → w.rev < e → Over s w ∨ w ∈ l
  raiseClock_past : ∀ e, v.raiseClock = some e → e ≤ s.now
  raiseList : ∀ e l, v.raiseClock = some e → v.raiseList = some l →
    ∀ w ∈ s.stamped, w.rev < e → w.id ∈ l ∨ Over s w

structure Inv (s : State) : Prop where
  latest : Closed s s.latest
  proc : ∀ p, ProcInv s p (s.proc p)
  used_asked : ∀ i ∈ s.used, ∃ p n, (p, i, n) ∈ s.joins
  first_past : ∀ p i n, (p, i, n) ∈ s.joins → n < s.now
  one_owner : ∀ p q i n m, (p, i, n) ∈ s.joins → (q, i, m) ∈ s.joins → p = q
  stamped_used : ∀ w ∈ s.stamped, w.id ∈ s.used
  listed_or_over : ∀ w ∈ s.stamped,
    Over s w ∨ ∃ p n, (p, w.id, n) ∈ s.joins ∧ w ∈ (s.proc p).under
  tries_own : ∀ w i, (w, i) ∈ s.tries → i = w.id ∧ w ∈ s.stamped
  refused_over : ∀ w ∈ s.refusedForGood, w ∈ s.stamped ∧ (w ∈ s.barred ∨ w.id ∉ s.places)
  numbers : ∀ i n, (i, n) ∈ s.numbers →
    n < s.now ∧ ∀ w ∈ s.stamped, w.id = i → w.rev ≤ n → Over s w
  raises : ∀ n ∈ s.raises, Closed s n
  acked : ∀ w ∈ s.acked, w ∈ s.stored ∧ w.rev ≤ s.latest

theorem inv_initial {now latest : Int} (h : latest < now) : Inv (initial now latest) := by
  have proc : ∀ p, ProcInv (initial now latest) p ((initial now latest).proc p) :=
    fun _ => by constructor <;> simp [initial]
  constructor
  case proc => exact proc
  all_goals simp [initial, Closed, h]

theorem over_step {s s' w} (inv : Inv s) (st : Step .all s s') (hw : w ∈ s.stamped)
    (h : Over s w) : Over s' w := by
  cases st
  case join p i n _ _ fresh =>
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inr fun m => ?_)
      rcases List.mem_cons.mp m with e | m
      · exact fresh rfl (e ▸ inv.stamped_used w hw)
      · exact h m
  case remove i =>
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr fun m => h (List.mem_filter.mp m).1)
  case store =>
    rcases h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · exact .inr h
  case bar =>
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl (List.mem_cons_of_mem _ h))
    · exact .inr (.inr h)
  all_goals exact h

/-- What a step stamps is at or after actual time, so it isn't at or before a closed
revision. -/
theorem stamped_step {r s s' w} (st : Step r s s') (hw : w ∈ s'.stamped) :
    w ∈ s.stamped ∨ s.now ≤ w.rev := by
  cases st
  case stamp p i name l _ hl _ =>
    rcases List.mem_cons.mp hw with rfl | h
    · exact .inr hl
    · exact .inl h
  all_goals exact .inl hw

theorem stamped_stays {r s s' w} (st : Step r s s') (hw : w ∈ s.stamped) : w ∈ s'.stamped := by
  cases st
  case stamp => exact List.mem_cons_of_mem _ hw
  all_goals exact hw

theorem stored_stays {r s s' w} (st : Step r s s') (hw : w ∈ s.stored) : w ∈ s'.stored := by
  cases st
  case store => exact List.mem_cons_of_mem _ hw
  all_goals exact hw

theorem now_step {r s s'} (st : Step r s s') : s.now ≤ s'.now := by
  cases st
  case tick t h => exact h
  all_goals exact Int.le_refl _

theorem closed_step {s s' n} (inv : Inv s) (st : Step .all s s') (h : Closed s n) :
    Closed s' n := by
  have hn := now_step st
  refine ⟨Int.lt_of_lt_of_le h.1 hn, fun w hw hr => ?_⟩
  rcases stamped_step st hw with old | new
  · exact over_step inv st old (h.2 w old hr)
  · have := h.1; omega

theorem used_stays {r s s' i} (st : Step r s s') (h : i ∈ s.used) : i ∈ s'.used := by
  cases st
  case join => exact List.mem_cons_of_mem _ h
  all_goals exact h

theorem joins_stays {r s s' j} (st : Step r s s') (h : j ∈ s.joins) : j ∈ s'.joins := by
  cases st
  case askJoin => exact List.mem_cons_of_mem _ h
  all_goals exact h

/-- A new request to join can't name the id of a write already stamped. -/
theorem joins_of_stamped {s s' q m w} (inv : Inv s) (st : Step .all s s') (hw : w ∈ s.stamped)
    (h : (q, w.id, m) ∈ s'.joins) : (q, w.id, m) ∈ s.joins := by
  cases st
  case askJoin p i e _ fresh =>
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨q', m', hm⟩ := inv.used_asked _ (inv.stamped_used w hw)
      exact absurd (congrArg (fun x => x.2.1) h) (fresh rfl _ hm)
    · exact h
  all_goals exact h

/-- A step leaves what the invariant says of a process true, so only what the step
changes in a process is left to show. -/
theorem ProcInv.step {s s' p v} (h : ProcInv s p v) (inv : Inv s) (st : Step .all s s') :
    ProcInv s' p v where
  own_id i hi := by
    obtain ⟨hu, n, hn⟩ := h.own_id i hi
    exact ⟨used_stays st hu, n, joins_stays st hn⟩
  under_stamped w hw := stamped_stays st (h.under_stamped w hw)
  clock_past e he := Int.le_trans (h.clock_past e he) (now_step st)
  listed e l hc hl w hw := fun ⟨m, hm⟩ hr => by
    rcases stamped_step st hw with old | new
    · exact (h.listed e l hc hl w old ⟨m, joins_of_stamped inv st old hm⟩ hr).imp
        (over_step inv st old) id
    · have := h.clock_past e hc; omega
  raiseClock_past e he := Int.le_trans (h.raiseClock_past e he) (now_step st)
  raiseList e l hc hl w hw hr := by
    rcases stamped_step st hw with old | new
    · exact (h.raiseList e l hc hl w old hr).imp id (over_step inv st old)
    · have := h.raiseClock_past e hc; omega

theorem latest_step {r s s'} (atomic : r.raiseAtomic = true) (st : Step r s s') :
    s.latest ≤ s'.latest := by
  cases st
  case raise n _ _ h => exact Int.le_of_lt h
  case raiseWrite n h _ => simp [atomic] at h
  all_goals exact Int.le_refl _

theorem upd_same (f p v) : upd f p v p = v := by simp [upd]

theorem upd_other {f p v q} (h : q ≠ p) : upd f p v q = f q := by simp [upd, h]

/-- A step that changes one process keeps a fact about every process if it keeps it
for that one. -/
theorem upd_all {f : Nat → Process} {p v} {P : Nat → Process → Prop}
    (old : ∀ q, P q (f q)) (new : P p v) : ∀ q, P q (upd f p v q) := by
  intro q
  by_cases h : q = p
  · subst h; rw [upd_same]; exact new
  · rw [upd_other h]; exact old q

/-- Every stamped write is still on its list after a step that leaves the lists as
they were. -/
theorem Inv.keeps_under {s : State} (inv : Inv s) (p : Nat) (v : Process)
    (hunder : v.under = (s.proc p).under) :
    ∀ w ∈ s.stamped, Over s w ∨ ∃ q n, (q, w.id, n) ∈ s.joins ∧ w ∈ (upd s.proc p v q).under := by
  intro w hw
  have under : ∀ q, (upd s.proc p v q).under = (s.proc q).under :=
    upd_all (P := fun q x => x.under = (s.proc q).under) (fun _ => rfl) hunder
  exact (inv.listed_or_over w hw).imp id fun ⟨q, n, hm, hu⟩ => ⟨q, n, hm, (under q).symm ▸ hu⟩

theorem inv_step {s s'} (inv : Inv s) (st : Step .all s s') : Inv s' := by
  have hover : ∀ w ∈ s.stamped, Over s w → Over s' w := fun w hw h => over_step inv st hw h
  have hclosed : ∀ n, Closed s n → Closed s' n := fun n h => closed_step inv st h
  have hlatest := hclosed _ inv.latest
  have hraises : ∀ n ∈ s.raises, Closed s' n := fun n h => hclosed n (inv.raises n h)
  have procs : ∀ q v, ProcInv s q v → ProcInv s' q v := fun _ _ h => h.step inv st
  have others := fun q => procs q _ (inv.proc q)
  cases st
  case tick t ht =>
    exact { inv with
      latest := hlatest
      proc := others
      first_past := fun p i n h => Int.lt_of_lt_of_le (inv.first_past p i n h) ht
      numbers := fun i n h => ⟨Int.lt_of_lt_of_le (inv.numbers i n h).1 ht, (inv.numbers i n h).2⟩
      raises := hraises }
  case askJoin p i e he fresh =>
    have more : ∀ q j m, (q, j, m) ∈ s.joins → (q, j, m) ∈ (p, i, e - 1) :: s.joins :=
      fun _ _ _ h => List.mem_cons_of_mem _ h
    exact { inv with
      latest := hlatest
      proc := others
      used_asked := fun j h => by
        obtain ⟨q, m, hm⟩ := inv.used_asked j h
        exact ⟨q, m, more _ _ _ hm⟩
      first_past := fun q j m h => by
        rcases List.mem_cons.mp h with h | h
        · cases h; show e - 1 < s.now; omega
        · exact inv.first_past q j m h
      one_owner := fun q q' j m m' h h' => by
        rcases List.mem_cons.mp h with h | h <;> rcases List.mem_cons.mp h' with h' | h'
        · cases h; cases h'; rfl
        · cases h; exact absurd rfl (fresh rfl _ h')
        · cases h'; exact absurd rfl (fresh rfl _ h)
        · exact inv.one_owner q q' j m m' h h'
      listed_or_over := fun w hw => by
        rcases inv.listed_or_over w hw with h | ⟨q, m, hm, hu⟩
        · exact .inl h
        · exact .inr ⟨q, m, more _ _ _ hm, hu⟩
      raises := hraises }
  case join p i n hj off fresh =>
    have unused : ∀ w ∈ s.stamped, w.id ≠ i :=
      fun w hw e => fresh rfl (e ▸ inv.stamped_used w hw)
    exact { inv with
      latest := hlatest
      proc := others
      used_asked := fun j h => by
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨p, n, hj⟩
        · exact inv.used_asked j h
      stamped_used := fun w hw => List.mem_cons_of_mem _ (inv.stamped_used w hw)
      listed_or_over := fun w hw => (inv.listed_or_over w hw).imp (hover w hw) id
      refused_over := fun w h => by
        obtain ⟨hw, ho⟩ := inv.refused_over w h
        refine ⟨hw, ho.imp id fun off m => ?_⟩
        rcases List.mem_cons.mp m with e | m
        · exact unused w hw e
        · exact off m
      numbers := fun j m h => by
        rcases List.mem_cons.mp h with h | h
        · cases h
          exact ⟨inv.first_past p _ _ hj, fun w hw e _ => absurd e (unused w hw)⟩
        · exact ⟨(inv.numbers j m h).1,
            fun w hw e hr => hover w hw ((inv.numbers j m h).2 w hw e hr)⟩
      raises := hraises }
  case learnJoined p i n hj hu =>
    exact { inv with
      latest := hlatest
      proc := upd_all others (procs p _ { inv.proc p with
        own_id := fun j h => by cases h; exact ⟨hu, n, hj⟩ })
      listed_or_over := inv.keeps_under p _ (by exact rfl)
      raises := hraises }
  case remove i =>
    exact { inv with
      latest := hlatest
      proc := others
      listed_or_over := fun w hw => (inv.listed_or_over w hw).imp (hover w hw) id
      refused_over := fun w h => by
        obtain ⟨hw, ho⟩ := inv.refused_over w h
        exact ⟨hw, ho.imp id fun off m => off (List.mem_filter.mp m).1⟩
      numbers := fun j m h =>
        ⟨(inv.numbers j m h).1, fun w hw e hr => hover w hw ((inv.numbers j m h).2 w hw e hr)⟩
      raises := hraises }
  case stamp p i name l hid hl fresh =>
    obtain ⟨hu, m, hm⟩ := (inv.proc p).own_id i hid
    have new : ∀ w ∈ (⟨name, i, l⟩ : Write) :: s.stamped, w = ⟨name, i, l⟩ ∨ w ∈ s.stamped :=
      fun _ h => List.mem_cons.mp h
    have old : ∀ w ∈ s.stamped, w ∈ (⟨name, i, l⟩ : Write) :: s.stamped :=
      fun _ h => List.mem_cons_of_mem _ h
    exact { inv with
      latest := hlatest
      proc := upd_all others { others p with
        under_stamped := fun w h => by
          rcases List.mem_cons.mp h with rfl | h
          · exact List.mem_cons_self
          · exact old w ((inv.proc p).under_stamped w h) }
      stamped_used := fun w h => by
        rcases new w h with rfl | h
        · exact hu
        · exact inv.stamped_used w h
      listed_or_over := fun w h => by
        rcases new w h with rfl | h
        · refine .inr ⟨p, m, hm, ?_⟩
          simp [upd]
        · rcases inv.listed_or_over w h with h | ⟨q, m', hm', hun⟩
          · exact .inl h
          · refine .inr ⟨q, m', hm', ?_⟩
            exact upd_all (P := fun q' v => w ∈ (s.proc q').under → w ∈ v.under)
              (fun _ h => h) (fun h => List.mem_cons_of_mem _ h) q hun
      tries_own := fun w j h => ⟨(inv.tries_own w j h).1, old w (inv.tries_own w j h).2⟩
      refused_over := fun w h => ⟨old w (inv.refused_over w h).1, (inv.refused_over w h).2⟩
      numbers := fun j n h => by
        have hn := (inv.numbers j n h).1
        refine ⟨hn, fun w hw hid hr => ?_⟩
        rcases new w hw with rfl | hw
        · exact absurd hr (show ¬ l ≤ n by omega)
        · exact (inv.numbers j n h).2 w hw hid hr
      raises := hraises }
  case send p i w hun keep _ _ =>
    exact { inv with
      latest := hlatest
      proc := others
      tries_own := fun w' j h => by
        rcases List.mem_cons.mp h with h | h
        · cases h; exact ⟨keep rfl, (inv.proc p).under_stamped _ hun⟩
        · exact inv.tries_own w' j h
      raises := hraises }
  case store w i ht _ _ =>
    exact { inv with
      latest := hlatest
      proc := others
      listed_or_over := fun w' hw' => (inv.listed_or_over w' hw').imp (hover w' hw') id
      numbers := fun j m h =>
        ⟨(inv.numbers j m h).1, fun w' hw' e hr => hover w' hw' ((inv.numbers j m h).2 w' hw' e hr)⟩
      raises := hraises
      acked := fun w' h => ⟨List.mem_cons_of_mem _ (inv.acked w' h).1, (inv.acked w' h).2⟩ }
  case bar w =>
    exact { inv with
      latest := hlatest
      proc := others
      listed_or_over := fun w' hw' => (inv.listed_or_over w' hw').imp (hover w' hw') id
      refused_over := fun w' h => by
        obtain ⟨hw', ho⟩ := inv.refused_over w' h
        exact ⟨hw', ho.imp (List.mem_cons_of_mem _) id⟩
      numbers := fun j m h =>
        ⟨(inv.numbers j m h).1, fun w' hw' e hr => hover w' hw' ((inv.numbers j m h).2 w' hw' e hr)⟩
      raises := hraises }
  case refuseForGood w i ht why =>
    obtain ⟨hi, hw⟩ := inv.tries_own w i ht
    exact { inv with
      latest := hlatest
      proc := others
      refused_over := fun w' h => by
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨hw, why.symm.imp id fun h => hi ▸ h.2⟩
        · exact inv.refused_over w' h
      raises := hraises }
  case refuseForNow w i _ => exact { inv with latest := hlatest, proc := others, raises := hraises }
  case settle p w hun why =>
    have done : Over s w := by
      rcases why with h | h | ⟨h, _⟩
      · exact .inl h
      · exact .inr (inv.refused_over w h).2
      · exact absurd h (by decide)
    exact { inv with
      latest := hlatest
      proc := upd_all others (procs p _ { inv.proc p with
        under_stamped := fun w' h => (inv.proc p).under_stamped w' (List.mem_filter.mp h).1 })
      listed_or_over := fun w' hw' => by
        by_cases same : w' = w
        · exact .inl (same ▸ done)
        rcases inv.listed_or_over w' hw' with h | ⟨q, m, hm, hu⟩
        · exact .inl h
        · refine .inr ⟨q, m, hm, ?_⟩
          exact upd_all (P := fun q' v => w' ∈ (s.proc q').under → w' ∈ v.under)
            (fun _ h => h) (fun h => List.mem_filter.mpr ⟨h, by simpa using same⟩) q hu
      raises := hraises }
  case readClock p e he =>
    exact { inv with
      latest := hlatest
      proc := upd_all others (procs p _ { inv.proc p with
        clock_past := fun e' h => by cases h; exact he
        listed := fun _ _ _ h => by simp [Rules.all] at h })
      listed_or_over := inv.keeps_under p _ (by exact rfl)
      raises := hraises }
  case readUnder p =>
    exact { inv with
      latest := hlatest
      proc := upd_all others (procs p _ { inv.proc p with
        listed := fun e l _ h w hw ⟨m, hm⟩ _ => by
          cases h
          rcases inv.listed_or_over w hw with h | ⟨q, m', hm', hu⟩
          · exact .inl h
          · cases inv.one_owner _ _ _ _ _ hm hm'
            exact .inr hu })
      listed_or_over := inv.keeps_under p _ (by exact rfl)
      raises := hraises }
  case publish p i n e l hid hc hl hn below =>
    obtain ⟨_, m, hm⟩ := (inv.proc p).own_id i hid
    exact { inv with
      latest := hlatest
      proc := others
      numbers := fun j k h => by
        rcases List.mem_cons.mp h with h | h
        · cases h
          have he := (inv.proc p).clock_past e hc
          refine ⟨show n < s.now by omega, fun w hw hwi hr => ?_⟩
          rcases (inv.proc p).listed e l hc hl w hw ⟨m, hwi ▸ hm⟩ (by omega) with h | h
          · exact h
          · have := below w h; omega
        · exact inv.numbers j k h
      raises := hraises }
  case raiseReadClock p e he =>
    exact { inv with
      latest := hlatest
      proc := upd_all others (procs p _ { inv.proc p with
        raiseClock_past := fun e' h => by cases h; exact he
        raiseList := fun _ _ _ h => by simp [Rules.all] at h })
      listed_or_over := inv.keeps_under p _ (by exact rfl)
      raises := hraises }
  case raiseReadList p =>
    exact { inv with
      latest := hlatest
      proc := upd_all others (procs p _ { inv.proc p with
        raiseList := fun _ l _ h w _ _ => by
          cases h
          by_cases on : w.id ∈ s.places
          · exact .inl on
          · exact .inr (.inr (.inr on)) })
      listed_or_over := inv.keeps_under p _ (by exact rfl)
      raises := hraises }
  case askRaise p n e l hc hl hn low =>
    exact { inv with
      latest := hlatest
      proc := others
      raises := fun k h => by
        rcases List.mem_cons.mp h with rfl | h
        · have he := (inv.proc p).raiseClock_past e hc
          refine ⟨show k < s.now by omega, fun w hw hr => ?_⟩
          rcases (inv.proc p).raiseList e l hc hl w hw (by omega) with on | over
          · obtain ⟨m, hm, hi, hle⟩ := low _ on
            exact (inv.numbers m.1 m.2 hm).2 w hw hi.symm (by omega)
          · exact over
        · exact inv.raises k h }
  case raise n _ hn hlt =>
    exact { inv with
      latest := hraises n hn
      proc := others
      raises := hraises
      acked := fun w h => ⟨(inv.acked w h).1, Int.le_trans (inv.acked w h).2 (Int.le_of_lt hlt)⟩ }
  case raiseCompare _ h _ _ => exact absurd h (by decide)
  case raiseWrite _ h _ => exact absurd h (by decide)
  case ack w hs hr =>
    exact { inv with
      latest := hlatest
      proc := others
      raises := hraises
      acked := fun w' h => by
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨hs, hr⟩
        · exact inv.acked w' h }

theorem reachable_inv {s} (h : Reachable .all s) : Inv s := by
  induction h with
  | init now latest h => exact inv_initial h
  | step _ st ih => exact inv_step ih st

/-! ## Guarantees -/

/-- A step stores nothing new of a write that is over. -/
theorem over_not_stored {s s'} (inv : Inv s) (st : Step .all s s') {w : Write}
    (over : Over s w) (new : w ∈ s'.stored) : w ∈ s.stored := by
  cases st
  case store v i ht open_ cond =>
    rcases List.mem_cons.mp new with rfl | old
    · have hi := (inv.tries_own w i ht).1
      rcases over with h | h | h
      · exact h
      · exact absurd h open_
      · exact absurd (hi ▸ cond rfl) h
    · exact old
  all_goals exact new

/-- **P6**: the latest revision is closed. -/
theorem latest_closed {s} (h : Reachable .all s) : Closed s s.latest := (reachable_inv h).latest

/-- **P6**: no step stores a write at or before the latest revision that wasn't
stored already. -/
theorem no_store_at_or_before_latest {s s'} (h : Reachable .all s) (st : Step .all s s')
    {w : Write} (new : w ∈ s'.stored) (early : w.rev ≤ s.latest) : w ∈ s.stored := by
  have inv := reachable_inv h
  by_cases hw : w ∈ s.stamped
  · exact over_not_stored inv st (inv.latest.2 w hw early) new
  · cases st
    case store v i ht _ _ =>
      rcases List.mem_cons.mp new with rfl | old
      · exact absurd (inv.tries_own w i ht).2 hw
      · exact old
    all_goals exact new

/-- **P6**: the latest revision never goes down. -/
theorem latest_never_goes_down {s s'} (t : Steps .all s s') : s.latest ≤ s'.latest := by
  induction t with
  | refl => exact Int.le_refl _
  | step _ st ih => exact Int.le_trans ih (latest_step rfl st)

/-- **P6**, over any number of steps: once a revision has been the latest, what is
stored at or before it never changes. -/
theorem view_at_latest_never_changes {s s'} (h : Reachable .all s) (t : Steps .all s s')
    {w : Write} (early : w.rev ≤ s.latest) : w ∈ s'.stored ↔ w ∈ s.stored := by
  induction t with
  | refl => exact Iff.rfl
  | step before st ih =>
    refine ⟨fun new => ih.mp ?_, fun old => stored_stays st (ih.mpr old)⟩
    have := latest_never_goes_down before
    exact no_store_at_or_before_latest (h.steps before) st new (by omega)

/-- **P5**: an acknowledged write is stored, and the latest revision has reached
its revision. -/
theorem acked_is_readable {s} (h : Reachable .all s) {w : Write} (a : w ∈ s.acked) :
    w ∈ s.stored ∧ w.rev ≤ s.latest := (reachable_inv h).acked w a

theorem acked_stays {r s s'} (t : Steps r s s') {w : Write} (a : w ∈ s.acked) : w ∈ s'.acked := by
  induction t with
  | refl => exact a
  | step _ st ih =>
    cases st
    case ack => exact List.mem_cons_of_mem _ ih
    all_goals exact ih

/-- **P4**: a write that is stamped after another was acknowledged takes a later
revision. -/
theorem later_write_takes_later_revision {s s' s''} (h : Reachable .all s) {w₁ w₂ : Write}
    (a : w₁ ∈ s.acked) (t : Steps .all s s') (st : Step .all s' s'')
    (before : w₂ ∉ s'.stamped) (after : w₂ ∈ s''.stamped) : w₁.rev < w₂.rev := by
  have inv := reachable_inv (h.steps t)
  have r := (inv.acked w₁ (acked_stays t a)).2
  have c := inv.latest.1
  rcases stamped_step st after with old | new
  · exact absurd old before
  · omega

/-- A write that has left every list under way is stored, or never will be. -/
theorem settled_is_final {s s'} (h : Reachable .all s) (t : Steps .all s s') {w : Write}
    (hw : w ∈ s.stamped) (gone : ∀ p, w ∉ (s.proc p).under) (later : w ∈ s'.stored) :
    w ∈ s.stored := by
  have over : Over s w := by
    rcases (reachable_inv h).listed_or_over w hw with h | ⟨p, _, _, hu⟩
    · exact h
    · exact absurd hu (gone p)
  have keeps : ∀ s', Steps .all s s' →
      Over s' w ∧ w ∈ s'.stamped ∧ (w ∈ s'.stored → w ∈ s.stored) := by
    intro s' t
    induction t with
    | refl => exact ⟨over, hw, id⟩
    | step before st ih =>
      obtain ⟨ov, stp, sto⟩ := ih
      have inv := reachable_inv (h.steps before)
      exact ⟨over_step inv st stp ov, stamped_stays st stp,
        fun new => sto (over_not_stored inv st ov new)⟩
  exact (keeps s' t).2.2 later

end SungmaWrite
