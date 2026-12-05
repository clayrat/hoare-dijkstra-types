(* The native reference of lecture 10 (see native_std.ml): the oracles
   over an oracle (Oracle/), for any obligations: they see neither
   algorithm. *)

open Native_std

(* ---- the split of disequalities (Oracle/Neq.v) ---- *)

let is_neq = function FNot (FEq _) -> true | _ -> false
let alts = function FNot (FEq (t, u)) -> [ FLt (t, u); FLt (u, t) ] | h -> [ h ]

(* One element of every list, in every combination, the first varying
   slowest. *)
let rec choices = function
  | [] -> [ [] ]
  | xs :: l -> List.concat_map (fun x -> List.map (fun c -> x :: c) (choices l)) xs

let neq_parts ob =
  let hs = List.concat_map conjuncts ob.ob_hyps in
  if List.exists is_neq hs then List.map (fun hs' -> { ob with ob_hyps = hs' }) (choices (List.map alts hs)) else [ ob ]

let rec judge_all oracle = function
  | [] -> Proved []
  | ob :: obs -> (
      match oracle ob with
      | Proved c -> ( match judge_all oracle obs with Proved cs -> Proved (c :: cs) | Refuted m -> Refuted m | Unknown w -> Unknown w)
      | Refuted m -> Refuted m
      | Unknown w -> Unknown w)

let neq_oracle oracle ob = judge_all oracle (neq_parts ob)

(* ---- a table of lemmas (Oracle/Lemmas.v) ---- *)

(* An entry: a name and an obligation; the proof is Rocq's. *)
type lemma_entry = { lm_name : string; lm_ob : obligation }

(* The certificate of the inner oracle, or the name of a lemma. *)
type 'c lproof = Inner of 'c | Lemma of string

let lookup table ob = List.find_opt (fun e -> e.lm_ob = ob) table

let lemma_oracle table oracle ob =
  match oracle ob with
  | Proved c -> Proved (Inner c)
  | Refuted m -> Refuted m
  | Unknown why -> ( match lookup table ob with Some e -> Proved (Lemma e.lm_name) | None -> Unknown why)
