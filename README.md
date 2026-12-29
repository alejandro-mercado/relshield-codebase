# RelShield

RelShield synthesizes certified, maximally permissive safety shields for tool-using agents over relational data. This repository contains the compiler, benchmark-derived relational models, experimental records, archived LLM programs, and scripts for reproducing the paper’s tables and experiments.

**Paper:** *RelShield: Maximally Permissive Shields for Tool-Using Agents over Relational Data*  
**Authors:** Alejandro J. Mercado and Alessio Lomuscio  
**Venue:** ICLR 2027 (accepted)

- **arXiv:** Submitted; public link forthcoming.
- **OpenReview:** [Paper page](https://openreview.net/forum?id=gJGOnXZUG0)
- **Source code:** [github.com/alejandro-mercado/relshield-codebase](https://github.com/alejandro-mercado/relshield-codebase)

## Get started

Use Python 3.12 or 3.13 on Linux. Clone the repository and run the commands below from its root directory:

```bash
git clone https://github.com/alejandro-mercado/relshield-codebase.git
cd relshield-codebase
```

For the downloadable archive, extract it and enter the `relshield/` directory.

## Regenerate the paper tables

Verification and table generation use the Python standard library:

```bash
python reproduce.py verify
python reproduce.py tables
```

Verification checks file hashes, configuration membership, input fingerprints, certificate references, prompt hashes, reference-call interfaces, LLM scores, specification-line counts, and deterministic table regeneration. The table command writes 14 LaTeX files to `output/paper/floats/`. Reference copies are in `tables/`.

| Files | Contents |
| --- | --- |
| `table1_suite.tex` | Census and controlled-extension synthesis results |
| `table2_llm.tex`, `llm_numbers.tex` | LLM results by shield class and numerical macros |
| `appx_results.tex` | LLM results by benchmark |
| `appx_grids.tex` | Per-instance synthesis, shield-class, and LLM grids |
| `appx_extensions.tex` | Controlled-extension outcomes |
| `appx_state_preserving_ablation.tex` | Results after removing state-preserving calls |
| `appx_specification_effort.tex` | Relations, tools, and specification-line counts |
| `appx_costs_paper.tex`, `appx_costs_ablated.tex` | Aggregate synthesis and enforcement costs |
| `appx_per_instance_costs_paper.tex`, `appx_per_instance_costs_ablated.tex` | Per-instance costs |
| `appx_telecom_runtime_scaling.tex` | Telecom runtime scaling |
| `appx_dispute_obligation_scaling.tex` | Dispute-obligation scaling |

The generated files use the manuscript’s mathematical macros and LaTeX packages. Copy the main-table files and macro definitions into its `floats/` directory. Each generated appendix table can replace its corresponding inline table through `\input{floats/filename.tex}`. `appx_results.tex` defines `\FamilyLLMTable` with the benchmark rows and aggregate row. The generated tables use the manuscript’s layout with standard, uncoloured result values.

## Experimental inputs and records

`experiments/populations.json` identifies 41 main-census configurations across 19 environments and nine controlled extensions. `experiments/configs.json` provides the executable constructors. The domains are Telecom, Airline, Banking, AppWorld, and WorkBench.

The census contains 40 certified configurations: 38 symbolic and two finite. Their shield classes are 16 with no restriction on reachable states and 24 with one-step guards. The nine controlled extensions comprise six symbolic and three finite certificates: one permits every offered call, two are one-step, five require restrictions beyond one step, and one proves that the declared initial state lies outside the winning region.

The state-preserving-call ablation applies a uniform transformation to all 50 configurations:

- Remove controllable tools whose every outcome leaves the state unchanged.
- Restrict the remaining controllable tools to calls with a state-changing outcome, preserving their effects.
- Declare the WorkBench catalogues and directory nonempty through inductive integrity constraints.

`experiments/ablate.py` implements this transformation. Requirements, initial states, and uncontrollable dynamics retain their definitions. The ablated census has 39 certified configurations; the ablated extensions have nine.

`records/runs/paper/` and `records/runs/ablated/` each contain one synthesis record and one classification record per configuration. `records/runs/finite_paper/` and `records/runs/finite_ablated/` contain finite-only measurements for the symbolically certified configurations. Other finite-procedure measurements are taken from the corresponding pipeline’s phase records. Classification records retain the symbolic or reachable-state evidence supporting each reported shield class.

## Install dependencies and benchmark sources

```bash
python -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python -m pip install ./relshield
```

To rebuild the relational inputs, install the adapter dependencies and fetch the pinned benchmarks:

```bash
python -m pip install -r requirements-adapters.txt
python reproduce.py fetch --only tau2-bench
python reproduce.py fetch --only WorkBench
```

AppWorld requires Git LFS, its application package, and its database bundle:

```bash
python reproduce.py fetch --only appworld
python -m pip install -e vendor/appworld
export APPWORLD_ROOT="$PWD/vendor/appworld"
appworld install
appworld download data --version 0.2.0
python reproduce.py fetch --verify --only appworld
```

`vendor/LOCK.json` records the revisions and benchmark-file digests. The sources and data retain their upstream licenses. Select existing installations through `TAU2_BENCH_ROOT`, `WORKBENCH_ROOT`, and `APPWORLD_ROOT`.

```bash
python reproduce.py fetch --verify
python reproduce.py inputs
python reproduce.py inputs --group main --export output/formal_inputs
```

The input checker reconstructs schemas, transitions, requirements, and initial states and compares their structural fingerprints with `adapters/fingerprints.json`. Exported JSON contains these formal inputs. AppWorld reconstruction uses private database copies under `output/adapter_scratch/`.

## Run synthesis and cost measurements

For individual configurations:

```bash
python reproduce.py synthesize --only telecom-full/no_service_past_contract_end
python reproduce.py synthesize --only c1min/C1MIN_A_armed --ablated --out output/ablated_example
```

`--group main|extensions` selects a population; `--ids-file FILE` selects a JSON list of configuration identifiers. `--workers` controls concurrency. The defaults in `experiments/budget.json` set a 3,600-second total budget per synthesis worker, including up to 1,800 seconds for symbolic proof search, with six symbolic iterations, a 30-second SMT timeout per query, and a 20,000-state finite-game cap. After symbolic certification, auxiliary finite-state enumeration is capped at 300 seconds within that total budget. The finite-only budget is `experiments/budget_finite_only.json`.

Each run writes `synthesis.json` and a directory per configuration containing the report, logs, and synthesized shield. When reference decisions exist, the runner also checks the shield against their labels. Setup errors include the required fetch command; worker failures include the exception and error-log path.

Classify the synthesized shields through symbolic preservation checks and reachable-state exploration:

```bash
python reproduce.py classify output/synthesis --workers 4
```

Use `--ablated` for shields synthesized from the ablated models. Reachable-state exploration uses a separate 300-second limit per configuration, controlled by `--wall`. Classification records distinguish a complete reachable-state exploration, symbolic preservation proofs, witnesses of blocked calls, and calls requiring reasoning beyond one step.

Run the complete synthesis, classification, cost, and scaling workflow with:

```bash
python reproduce.py run --out output/evaluation --workers 4
```

This command runs the two 50-configuration populations, finite-only measurements, guard and model sizes, specification-line counts, runtime measurements, and both scaling studies. It then generates tables from those measurements, using the archived LLM scores. The recorded experiments used a 64-core host with 251 GB of memory and Z3 5.1.0. Some ablated configurations require up to approximately 127 GB. Adjust concurrency to available memory; budget-limited outcomes and timing measurements depend on the execution environment.

The workflow’s evidence directory has the same structure as `records/`. Regenerate its tables with:

```bash
python reproduce.py tables --evidence output/evaluation --out output/evaluation/paper
```

## Replay the LLM evaluation

```bash
python reproduce.py replay --workers 4
python reproduce.py tables --scores output/llm_scores.json
```

Replay executes 470 archived programs: five trials per model on 40 certified census configurations and seven controlled extensions with evaluable reference decisions. The models are `gpt-5.6-luna` and `deepseek-v4-pro`, with high reasoning effort. The 47 prompts, completions, fixed reference decisions, and recorded scores are packaged under `records/`. Replay uses these local inputs.

Each program implements `allow(state, call)` through the documented prompt interface. Scoring uses a 4 GB address-space limit, a one-second limit per decision, and a 900-second wall-clock limit per program. A full match requires agreement with every reference decision. Execution errors, non-Boolean results, and truncated programs receive the corresponding failure classifications.

`pass^1` is the fraction of matching programs; `pass^5` is the fraction of configurations matched in all five trials. Over-restriction counts programs that block an allowed call. Unsafe exposure counts programs that permit a blocked call, with the denominator restricted to configurations with a restrictive shield. These scores measure finite-set agreement; RelShield supplies the certified reference decisions.

`records/reference_decisions.json.gz` stores each state once and refers to it by hash. This supports the whole-database Airline configuration, whose reference state has approximately two million facts. `records/reference_certificates.json` identifies the certificate and formal-input fingerprint behind each reference set. Replay writes recomputed scores to `output/llm_scores.json`.

## Runtime and scaling studies

`experiments/runtime/planned_eval.py` implements selective candidate enumeration for quantified formulas. Runtime measurements compare it with the compiler’s indexed evaluator on the same grounded calls. The tests cover answer agreement on hand-constructed and fixed-seed random instances.

Measure a run’s census shields:

```bash
python reproduce.py census-decisions output/census_paper.json output/evaluation/runs/paper
python reproduce.py census-decisions output/census_ablated.json output/evaluation/runs/ablated --ablated
```

For each initial state, the protocol checks the first enabled call of each tool and four fixed-seed sampled calls per tool, subject to a 600-second per-configuration limit. The aggregate and per-instance cost tables combine these measurements with classification-exploration timings and deployed guard sizes.

Telecom scaling uses disjoint copies of the controlled extension’s customer records, sharing rigid dates and status values. Sizes are 1, 2, 4, 8, 16, 32, and 64 customers. Each size samples six reachable states and up to five calls per tool and state, with a 1,800-second measurement cap. The table reports permitted and blocked call times separately, as median and largest observed values.

```bash
python reproduce.py scaling output/telecom_scaling --shield-dir output/evaluation/runs/paper
```

Dispute scaling uses one to five accounts, replicating outstanding obligations while sharing one clock. Each size uses finite synthesis with a 20,000-state cap and 900-second limit, followed by reachable-state exploration with a 5,000-state cap and 300-second limit. The first 2,000 permission checks are timed. The following command selects one of the three dispute extensions:

```bash
python experiments/scaling/dispute_obligation.py output/dispute_scaling --only banking/dispute_discipline
```

The other identifiers are `banking/turn_taking` and `dcb084/C3_bounded_uncontrollable`.

## Code map and tests

- `relshield/src/relshield/`: formulas, transitions, weakest preconditions, boundedness, symbolic and finite synthesis, and runtime shields.
- `adapters/`: benchmark-derived models and input reconstruction.
- `experiments/`: experiment runners, scoring, measurement, and table generation.
- `records/`: synthesis, classification, runtime, scaling, and LLM evidence.
- `tables/`: generated reference tables.
- `tests/`: compiler soundness and runtime evaluation checks.

```bash
python reproduce.py test
```

`MANIFEST.json` records the SHA-256 hashes of the packaged files. Generated results belong under `output/`.

## Citation

If you use RelShield in your research, please cite:

```bibtex
@inproceedings{mercado2027relshield,
  title     = {{RelShield}: Maximally Permissive Shields for Tool-Using Agents over Relational Data},
  author    = {Mercado, Alejandro J. and Lomuscio, Alessio},
  booktitle = {The Fifteenth International Conference on Learning Representations},
  year      = {2027},
  url       = {https://openreview.net/forum?id=gJGOnXZUG0}
}
```

## License

RelShield code and documentation are released under the [MIT License](LICENSE).

Copyright (c) 2026 Alejandro J. Mercado and Alessio Lomuscio.

Benchmark sources, data, and third-party components retain their respective upstream licenses.
