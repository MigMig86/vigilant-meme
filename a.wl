(* Representation:
   Var["x"]         -- variable x
   Lam["x", body]   -- lambda abstraction λx. body
   App[f, a]        -- application f a
   We will translate Lam-expressions to combinator expressions
   consisting of symbols K, S, and application App[..., ...].
*)

ClearAll[Var, Lam, App];

(* --------------------------------- *)
(* free variables *)
freeVars[Var[x_]] := {x};
freeVars[Lam[x_, body_]] := DeleteDuplicates@Complement[freeVars[body], {x}];
freeVars[App[f_, a_]] := DeleteDuplicates@Join[freeVars[f], freeVars[a]];

(* --------------------------------- *)
(* SKI combinator constructors *)
K = Symbol["K"];
S = Symbol["S"];
I := App[App[S, K], K];  (* identity as S K K *)

(* --------------------------------- *)
(* abstraction elimination: translate λx.E into S/K form *)
translate[Var[x_]] := Var[x];
translate[App[f_, a_]] := App[translate[f], translate[a]];

translate[Lam[x_, body_]] := Module[{fv = freeVars[body]},
  If[MemberQ[fv, x] === False,
    (* x not free in body: K (translate[body]) *)
    App[K, translate[body]],
    (* x free in body: use rules:
       λx.x => I
       λx.(E1 E2) => S (λx.E1) (λx.E2)
       otherwise => fallback (shouldn't be needed with above)
    *)
    Which[
      body === Var[x], I,
      Head[body] === App,
      App[ App[S, translate[Lam[x, body[[1]]]]], translate[Lam[x, body[[2]]]] ],
      True,
      (* fallback: wrap body as is *)
      App[K, translate[body]]
    ]
  ]
];

(* For multi-arg lambdas: convenience wrapper *)
translateMulti[vars_List, body_] := FoldRight[Lam, body, vars] /. Lam -> Lam; 
(* or use Fold to build nested Lam, then translate[] *)

(* --------------------------------- *)
(* helper to build nested lambdas easily *)
NestLam[vars_List, body_] := Fold[Lam[#2, #1] &, body, Reverse[vars]];

(* --------------------------------- *)
(* combinator evaluator / normalizer: repeatedly apply reduction rules *)
reduceOnce[expr_] := expr /. {
    App[App[K, x_], _y_] :> x,                                   (* K x y -> x *)
    App[App[App[S, f_], g_], x_] :> App[App[f, x], App[g, x]]    (* S f g x -> f x (g x) *)
};

fullReduce[expr_] := FixedPoint[Function[e, ReplaceRepeated[e, {
    App[App[K, x_], y_] :> x,
    App[App[App[S, f_], g_], x_] :> App[App[f, x], App[g, x]]
}]], expr];

(* Pretty-print helper to show expressions as usual lambda-like or SKI strings *)
toString[Var[x_]] := ToString[x];
toString[K] := "K";
toString[S] := "S";
toString[App[f_, a_]] := "(" <> toString[f] <> " " <> toString[a] <> ")";

(* Example usage *)

(* 1) identity λx.x *)
lm1 = NestLam[{"x"}, Var["x"]];
sk1 = translate[lm1];
(* sk1 should be I (S K K) *)
(* toString[fullReduce[sk1]] or toString[sk1] shows S(K K) form *)

(* 2) constant function λx.a  (returns 'a' ignoring x) *)
lm2 = NestLam[{"x"}, Var["a"]];
sk2 = translate[lm2];

(* 3) application example: (λx.a) b reduces to a *)
appExample = App[App[sk2, Var["b"]], Var["dummy"]]; (* K a b -> a *)
reducedApp = fullReduce[appExample];

(* 4) Church numeral 2: λf.λx.f (f x) *)
church2 = NestLam[{"f", "x"}, App[Var["f"], App[Var["f"], Var["x"]]]];
skChurch2 = translate[church2];

(* Print the examples *)
Print["lambda λx.x  -> SKI form: ", toString[sk1]];
Print["lambda λx.a  -> SKI form: ", toString[sk2]];
Print["(K a b) reduces to: ", toString[reducedApp]];
Print["Church numeral 2 in SKI form: ", toString[skChurch2]];
