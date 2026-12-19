
import discord
from discord.ext import commands
import subprocess
import os
import uuid
import asyncio
import secrets
import string
import re

TOKEN = "YOUR_BOT_TOKEN_HERE"

OBF_DIR = "/data/data/com.termux/files/home/67Fuscator"
LUA = "lua5.1"

TIMEOUT = 120
MAX_INPUT_BYTES = 5 * 1024 * 1024
MAX_OUTPUT_BYTES = 8 * 1024 * 1024

intents = discord.Intents.default()
intents.message_content = True

bot = commands.Bot(command_prefix="!", intents=intents)

TimesUsed = 0


def random_string(length):
    chars = string.ascii_uppercase + string.digits
    return ''.join(secrets.choice(chars) for _ in range(length))


def extract_lua(content):
    content = re.sub(
        r"^!obf(?:fuscate)?\b\s*",
        "",
        content,
        count=1,
        flags=re.IGNORECASE
    )

    match = re.search(
        r"```(?:lua)?[ \t]*\r?\n(.*?)```",
        content,
        flags=re.IGNORECASE | re.DOTALL
    )

    if match:
        return match.group(1)

    content = content.strip()

    if content:
        return content

    return None


@bot.event
async def on_ready():
    print(f"Logged in as {bot.user} (id={bot.user.id})")
    print("Bot is ready!")


@bot.event
async def on_message(message):
    global TimesUsed

    if message.author.bot:
        return

    content = message.content.strip()

    if not content.startswith("!"):
        return

    parts = content.split(maxsplit=1)
    command = parts[0].lower()

    if command not in ("!obf", "!obfuscate"):
        await message.channel.send("No.")
        return

    # Obfuscate is always enabled
    mode = "obfuscate"

    lua_content = None

    # Handle attachments
    if message.attachments:
        attachment = message.attachments[0]

        if attachment.size > MAX_INPUT_BYTES:
            await message.channel.send(
                "File is too big! Maximum size is 5 MB."
            )
            return

        # Accept both Lua and TXT files
        if not attachment.filename.lower().endswith((".lua", ".txt")):
            await message.channel.send(
                "There was an error while obfuscating your file"
            )
            return

        try:
            file_bytes = await attachment.read()

            if len(file_bytes) > MAX_INPUT_BYTES:
                await message.channel.send(
                    "File is too big! Maximum size is 5 MB."
                )
                return

            lua_content = file_bytes

        except Exception as e:
            print(f"Download error: {e}")

            await message.channel.send(
                "There was an error while obfuscating your file"
            )
            return

    else:
        # Handle code blocks and plain Lua code
        lua_text = extract_lua(content)

        if lua_text is None or not lua_text.strip():
            await message.channel.send(
                "There was an error while obfuscating your file"
            )
            return

        lua_content = lua_text.encode("utf-8")

    if len(lua_content) > MAX_INPUT_BYTES:
        await message.channel.send(
            "File is too big! Maximum size is 5 MB."
        )
        return

    job_id = uuid.uuid4().hex

    in_path = os.path.join(
        OBF_DIR,
        f"{job_id}_input.lua"
    )

    out_path = os.path.join(
        OBF_DIR,
        f"{job_id}_out.lua"
    )

    try:
        # Save input
        with open(in_path, "wb") as f:
            f.write(lua_content)

        # This message stays after completion
        await message.channel.send("Obfuscating")

        def run_obfuscator():
            return subprocess.run(
                [
                    LUA,
                    "cli.lua",
                    os.path.basename(in_path),
                    os.path.basename(out_path),
                    mode
                ],
                cwd=OBF_DIR,
                capture_output=True,
                text=True,
                timeout=TIMEOUT
            )

        result = await asyncio.to_thread(run_obfuscator)

        # Check obfuscator result
        if result.returncode != 0 or not os.path.isfile(out_path):

            error = (
                result.stderr or result.stdout or "Unknown error"
            )[-1500:]

            print("OBFUSCATOR ERROR:")
            print(error)
            print("RETURN CODE:", result.returncode)
            print("OUTPUT EXISTS:", os.path.isfile(out_path))

            await message.channel.send(
                "There was an error while obfuscating your file"
            )
            return

        # Check output size
        output_size = os.path.getsize(out_path)

        if output_size == 0:
            print("ERROR: Output file is empty")

            await message.channel.send(
                "There was an error while obfuscating your file"
            )
            return

        if output_size > MAX_OUTPUT_BYTES:
            await message.channel.send(
                "Output exceeds the 8 MB Discord upload limit."
            )
            return

        # Random output filename
        output_name = (
            f"77_{random_string(secrets.randbelow(10) + 5)}.lua"
        )

        # Send output message and file together
        await message.channel.send(
            content=f"Sending output <@{message.author.id}> (free version)",
            file=discord.File(
                out_path,
                filename=output_name
            )
        )

        TimesUsed += 1

        print(
            f"Sent output to {message.author} "
            f"({message.author.id})"
        )

        print("Times used:", TimesUsed)

    except subprocess.TimeoutExpired:
        print("ERROR: Obfuscation timed out")

        await message.channel.send(
            "There was an error while obfuscating your file"
        )

    except Exception as e:
        print("INTERNAL ERROR:")
        print(repr(e))

        await message.channel.send(
            "There was an error while obfuscating your file"
        )

    finally:
        # Remove temporary files
        for path in (in_path, out_path):
            try:
                os.remove(path)
            except FileNotFoundError:
                pass
            except OSError as e:
                print(f"Cleanup error: {e}")


if __name__ == "__main__":
    bot.run(TOKEN)
