#!/usr/bin/env python3
"""Regression tests for the wire audit's generated-helper exception."""
import unittest
from run_wire_refinement import check_proof_closure, CODEGEN_UNSAFE_ALLOWED


def row(name, *, unsafe=False, partial=False, kind="definition", refs=()):
    return {"name": name, "unsafe": unsafe, "partial": partial, "kind": kind,
            "references": list(refs), "proof_references": []}


class WireClosure(unittest.TestCase):
    def modules(self, target_refs):
        helper = next(iter(CODEGEN_UNSAFE_ALLOWED["Descriptor"]))
        return {
            "Descriptor": {"kernel_declarations": [row(helper, unsafe=True)], "axioms": {}},
            "Proof": {"kernel_declarations": [row("target", kind="theorem", refs=target_refs)],
                      "axioms": {"target": []}},
        }

    def test_unreachable_generated_helper_is_not_a_proof_dependency(self):
        check_proof_closure(self.modules([]))

    def test_direct_and_cross_module_unsafe_dependency_rejected(self):
        helper = next(iter(CODEGEN_UNSAFE_ALLOWED["Descriptor"]))
        with self.assertRaises(ValueError):
            check_proof_closure(self.modules([helper]))
        modules = self.modules(["bridge"])
        modules["Descriptor"]["kernel_declarations"].append(row("bridge", refs=[helper]))
        with self.assertRaises(ValueError):
            check_proof_closure(modules)

    def test_partial_or_axiomatic_dependency_rejected(self):
        for extra in [row("bad", partial=True), row("bad", kind="axiom")]:
            modules = self.modules(["bad"])
            modules["Descriptor"]["kernel_declarations"].append(extra)
            with self.assertRaises(ValueError):
                check_proof_closure(modules)


if __name__ == "__main__":
    unittest.main()
