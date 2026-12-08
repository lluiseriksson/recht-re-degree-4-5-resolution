#!/usr/bin/env python3
"""Strict pytest suite + zero-float AST audit for verify_zero_float.py."""
import ast
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'scripts'))
import verify_zero_float as vzf


def test_ast_zero_float_audit():
    src = (ROOT / 'scripts' / 'verify_zero_float.py').read_text(encoding='utf-8')
    tree = ast.parse(src)
    float_lits = [n for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)]
    float_calls = [
        n for n in ast.walk(tree)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == 'float'
    ]
    div_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Div)]
    assert len(float_lits) == 0, f'Found float literals: {float_lits}'
    assert len(float_calls) == 0, f'Found float() calls: {float_calls}'
    assert len(div_nodes) == 0, f'Found ast.Div nodes: {div_nodes}'


def test_full_symbolic_and_matrix_verification():
    res = vzf.run_all_verifications()
    assert res['total_orbit_eqs'] == 204
    assert res['total_zzn_minors'] == 97
    assert res['bruteforce_matrix_checks'] == 13
    assert res['certificates']['4L_sharp']['minors'] == 21
    assert res['certificates']['4U']['minors'] == 25
    assert res['certificates']['5L']['minors'] == 26
    assert res['certificates']['5U']['minors'] == 25
    assert res['counterexample_5_5_exact'] == ['-96387/80000', '-470844/390625']
    out_path = ROOT / 'certs_summary.json'
    import json
    out_path.write_text(json.dumps(res, indent=2, sort_keys=True) + '\n', encoding='utf-8')
