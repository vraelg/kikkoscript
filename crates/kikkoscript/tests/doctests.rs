//! Executes all live KikkoScript doctests in repository documentation so
//! tutorials and examples never drift from the compiler or VM.

use kikkoscript::doctest::{run_markdown_doctests, DocTestOutcome};

#[test]
fn learn_kikkoscript_in_y_minutes_doctests_all_pass() {
    let md = include_str!("../../../docs/learn-kikkoscript-in-y-minutes.md");
    let results = run_markdown_doctests("docs/learn-kikkoscript-in-y-minutes.md", md);
    assert!(
        results.len() >= 15,
        "expected full Learn KikkoScript in Y Minutes tutorial to contain >= 15 doctests, found {}",
        results.len()
    );

    let mut failures = Vec::new();
    for res in &results {
        if let DocTestOutcome::Failed(detail) = &res.outcome {
            failures.push(format!("{}:\n{}", res.name, detail));
        }
    }

    assert!(
        failures.is_empty(),
        "Learn KikkoScript in Y Minutes doctests failed ({}/{}):\n\n{}",
        failures.len(),
        results.len(),
        failures.join("\n\n---\n\n")
    );
}
