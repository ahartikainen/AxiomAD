//! Machine-readable, generated capability inventory for the public facade.
use axiomad::{CompileOptions, ExecutionPolicy, Operation};

fn main() {
    println!("operation,structured_v3_fast,bulk_v4_fast,bulk_v4_checked,bulk_v4_integer_checked,bulk_v4_certified,bulk_scalar_operand,shape_rule,facade_formal_status");
    for &op in Operation::ALL {
        let info = op.info();
        println!(
            "{},{},{},{},{},{},{},\"{}\",{}",
            info.name,
            op.supported(CompileOptions::default()),
            op.supported(CompileOptions::bulk(ExecutionPolicy::Fast)),
            op.supported(CompileOptions::bulk(ExecutionPolicy::Checked)),
            op.supported(CompileOptions::bulk(ExecutionPolicy::IntegerChecked)),
            op.supported(CompileOptions::bulk(ExecutionPolicy::Certified)),
            info.bulk_scalar_operand,
            info.shape_rule,
            info.facade_formal_status
        );
    }
}
