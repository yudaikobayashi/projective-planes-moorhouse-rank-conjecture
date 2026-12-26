@echo off
python "%~dp0compare_theory.py" 7 > "%~dp0compare_theory_p7.log" 2>&1
python "%~dp0compare_theory.py" 13 > "%~dp0compare_theory_p13.log" 2>&1
echo finished
