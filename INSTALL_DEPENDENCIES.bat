@echo off
chcp 65001 >nul
cd /d "%~dp0"
echo Установка графической библиотеки ATLAS...
py -3 -m pip install --upgrade pip
if errorlevel 1 goto failed
py -3 -m pip install -r requirements.txt
if errorlevel 1 goto failed
echo.
echo Готово. Запустите START_ATLAS.vbs.
pause
exit /b 0
:failed
echo Не удалось установить зависимости. Проверьте Python 3 и подключение к интернету.
pause
exit /b 1
