# Integer constant-product automated market makers

**Arthur Freitas Ramos**

- [Full proof document (PDF, 53 pages)](docs/proof-document.pdf)
- [Proof outline (PDF, 31 pages)](docs/proof-outline.pdf)

Verified with Isabelle2026: all 12 theories, 173 named statements (24 headline theorems), 234 checked fact instances and zero proof oracles. Both mandatory and advisory AFP lint passed with no findings. This is a standalone research development prepared for possible AFP submission, not an accepted AFP entry. The Rattlesnake specification is a worked mathematical case study; this work does not verify deployed bytecode or endorse any token or investment.


A reusable Isabelle/HOL mathematical development of integer rounding in
constant-product pools. The abstract reserve state has positive reserves
and share supply, with a parameterized lower bound on counted shares.
The reusable theories do not depend on a particular token program,
account representation, machine integer width, or fee schedule.

The main theorems identify exact rounding slack, quantify normalized
reserve ratio errors for proportional liquidity operations, characterize
equality along arbitrary finite liquidity paths, and compare split trades
and liquidity operations against a single operation with the same total.
The generic executable reserve transition system preserves positivity and
normalized product, including finite traces with refusals.

## Why integer rounding matters

A fee-free pool with reserves (1,3) pays 2 for a lump input of 2.
Two unit inputs instead pay 1 and 0, leaving a shortfall of 1.
The finite fragmentation theorem proves payout nonincrease for every
finite same-direction sequence, and bounds the shortfall strictly by
the number of nonzero operations. The analogous redemption theorem
assumes positive residual supply. This shortfall bound is sharp for
each positive number of steps n: the swap family has n unit inputs
from reserves (n²,n²), giving zero unit payouts and lump payout n−1.
For redemptions take k=n+1000, S=nk and R=(2n−1)k: each unit
redemption yields one unit, the lump yields 2n−1, residual supply is
at least 1000. Both families are machine-checked. The zero-output swap family is a generic arithmetic witness; it does not assert that a particular implementation accepts zero-output swaps. The mint theorem establishes the
opposite inequality for cost, without asserting this contraction bound.
## Worked accounting instantiation

The worked application is an independent Isabelle/HOL reference model of the natural-number
accounting specification in the Rattlesnake SWAP research, upstream revision
[9a417e8806788d8e8ae67c571ecbcfbaa42a20ff](https://github.com/BastianMIllan/rattlesnake/tree/9a417e8806788d8e8ae67c571ecbcfbaa42a20ff/research/swap)
(Apache-2.0 licensed). The specification and claims are in
[Rules.antt](https://github.com/BastianMIllan/rattlesnake/blob/9a417e8806788d8e8ae67c571ecbcfbaa42a20ff/research/swap/proof/theorem/src/Rules.antt)
and [Claims.antt](https://github.com/BastianMIllan/rattlesnake/blob/9a417e8806788d8e8ae67c571ecbcfbaa42a20ff/research/swap/proof/theorem/src/Claims.antt).
Different error codes are intentionally collapsed to None, not silently
treated as successful transactions. No proof or program text was copied.

The model separates reserves and unpaid fees from actual holdings. A
positive reserve, sufficient backing, and a minimum of 1000 unavailable
shares are explicit validity conditions. The delegated token-program
authentication of a withdrawal is outside the model; the arithmetic
checks the requested quantity against aggregate circulating shares.

## Reuse and scope

* Isabelle/HOL Main provides natural arithmetic, Euclidean division and
  its quotient/remainder inequalities, record updates, option and list
  types, and fold-based trace execution. In particular, use the existing
  floor-division inequalities instead of introducing a second division
  theory.
* Mnacho Echenim's AFP entry
  [Concentrated Liquidity Market Making Operations](https://isa-afp.org/entries/Concentrated_Liquidity_Market_Making_Operations.html)
  formalizes real-valued concentrated-liquidity grid operations and their
  transformations. This is the closest related AFP domain entry, but a
  different semantics from the one integer constant-product pool, fee
  debts, explicit deposits, rounding, and locked shares considered here.
  A direct dependency on CLMM is not needed; the normalized
  reserve value is represented by cross multiplication, with no rounding
  of the inequality itself.
* Yi Zhang, Xiaohong Chen and Daejun Park,
  [Formal Specification of Constant Product (x × y = k) Market Maker Model and Implementation](https://github.com/runtimeverification/verified-smart-contracts/blob/master/uniswap/x-y-k.pdf)
  (2018), analyze integer rounding and liquidity calculations in the
  Uniswap reference model, with partial mechanization.
* Julius Tranquilli and Naman Gupta,
  [Formal State-Machine Models for Uniswap v3 Concentrated-Liquidity AMMs](https://arxiv.org/abs/2512.06203)
  (2025), study single-tick rounding bounds and bounded TLA+ checks.
  Here the scope is an unbounded integer constant-product pool,
  arbitrary finite split payout and proportional liquidity paths,
  without tick crossing.
* Guillermo Angeris et al.,
  [An Analysis of Uniswap Markets](https://doi.org/10.21428/58320208.c9738e64)
  (2021), establish the disadvantage of splitting two continuous
  trades with retained fees. The finite bounds here isolate integer
  rounding in fee-free sequences.
* Pusceddu and Bartoletti,
  [Formalizing Automated Market Makers in the Lean 4 Theorem Prover](https://doi.org/10.4230/OASIcs.FMBC.2024.5),
  gives related mechanized economic AMM theory in Lean.

* Nielsen, Annenkov and Spitters, [Formalising Decentralised Exchanges
  in Coq](https://doi.org/10.1145/3573105.3575685), study interacting
  Dexter2 contracts on Tezos and contract implementation correctness.
* Dave, Sjöberg and Sun, [Towards Verified Price Oracles for
  Decentralized Exchange Protocols](https://doi.org/10.4230/OASIcs.FMBC.2021.1),
  verify a price-oracle AMM contract and an economic lower bound on
  price manipulation costs. Neither a contract-level proof nor an
  oracle-manipulation theorem is attempted here.


The upstream file-level theorem (Screen.antt, and Bytes.antt) additionally
relies on its Solana runtime and token-program models. This project does
not prove that theorem, bytecode refinement, signature authorization,
atomic rollback of a multi-instruction Solana transaction, chain-level withdrawal liveness (only eligible requests succeed in the
abstract model), fee recipient authentication, or fixed account configuration.
The upstream reported compute-unit measurements are experiments, not
Isabelle-verified costs. Machine-level obligations are reserved for subsequent work.

## Checked results

The Integer_Constant_Product_AMM session begins with three reusable theories; the remaining nine
retain the accounting instantiation, its opening algorithm and fixtures.

* Integer_AMM_Arithmetic: exact fee-free swap product difference equal
  to the Euclidean remainder, divisibility characterization of equality,
  and parameterized executable reserve transitions, including retained
  input/output fees, proportional liquidity operations, and refusal.
  The general transition and trace preserve valid reserves and normalized
  product.
* Integer_AMM: for each reserve, the change in reserve per share from a
  proportional operation is precisely the integer cross-product slack
  divided by the product of the old and new supply; the increase is less
  than the reciprocal of the new supply. Arbitrary finite accepted
  proportional-update paths satisfy a telescoping bound (sum of
  reciprocal post-operation supplies), and equality holds precisely if
  every step divides exactly. Two same-direction fee-free swaps or two
  withdrawals pay no more than their lump operation; two additions
  cost at least the lump amount. Strict examples are checked. These
  fragmentation comparisons exclude intervening operations.
* Integer_AMM_Contraction: exact residual-ceiling characterization,
  general contracting rounded rescaling chains, telescoping scale
  products, arbitrary finite same-direction fee-free swap and
  proportional redemption payout no larger than lump payout, with
  shortfall strictly less than the number of nonzero operations.
  Arbitrary finite proportional additions cost at least the lump
  amount. No intervening transactions or fees are permitted in these
  fragmentation comparisons.
* Rattlesnake_AMM: all nine post-opening operations, successful-step
  validity, exact asset conservation, preservation of the deposit,
  exact proportional withdrawals and refusal as identity.
* Rattlesnake_AMM_Open: bounded 64-round square-root opening algorithm,
  exact square-root inequalities, backing, minimum locked shares and
  positive circulating supply.
* Rattlesnake_AMM_Value: monotonic normalized product
  XY/S^2 for every accepted instruction and any finite trace including
  refusals. The executable buy, sell, add and withdrawal reserve projections agree with the generic reserve machine.
* Rattlesnake_AMM_Payout: per-instruction upper bounds on both payouts,
  backed and exact eligible withdrawals, and arbitrary finite sequences
  of eligible redemptions with enough aggregate circulating shares.
* Rattlesnake_AMM_Bounds: bounds on every stored value and paid amount,
  buy arithmetic intermediate bounds under the upstream fee-rate
  assumptions (each fee at most 1,000 basis points), no-profit
  immediate add/remove round trip per reserve, and equivalence of the
  integer cross-product inequality to the normalized real-value order.
* Rattlesnake_AMM_Trace: a fold trace and an independent ledger of
  accepted inputs and payouts; exact aggregate conservation and
  unchanged deposit; validity and normalized value from opening onward.
* Rattlesnake_AMM_Examples: actual numerical fixtures from the pinned
  public upstream README and trades.json (including its lifecycle buy,
  trades 1 and 2, rejection immediately above their quotes, and
  proportional redemption controls).
* Rattlesnake_AMM_Lifecycle: independent synthetic lifecycle with exact
  post-state and payout for opening, buy, donation-funded addition,
  sell, fee disbursements, both redemptions and retained locked dust;
  refusal of excess slippage, overflow and insufficient recipient rent.


* Rattlesnake_AMM_Rounding: equality of the fixed-round square root to
  HOL-Library.Discrete_Functions.floor_sqrt, greatest fundable mint
  quantity from the pair of deposits, exact modulo-based cross-product
  slack for proportional additions/removals, strict upper slack bound
  by the prior supply, divisibility characterization of zero slack,
  and boundary examples for initialization and rounding.

Reproduce the proof checks with:

    isabelle build -c -d . -o document=false Integer_Constant_Product_AMM

The document sources are registered in ROOT; proof verification is
independent of LaTeX availability. The proof document can be rendered on a separate environment from Isabelle-emitted LaTeX when the worker lacks TeX.

The existing AFP CLMM grid_info type (Grid_Information) uses three
int-to-real functions, for the square-root price grid, liquidity and
fees. Its clmm_dsc predicate (CLMM_Description) assumes a spanning grid,
finite liquidity and nonnegative fee fractions less than one. Those
model assumptions are not equivalent to this integer accounting
transition system. Importing the complete CLMM development would not
replace any of the rounding or state-accounting proofs.
