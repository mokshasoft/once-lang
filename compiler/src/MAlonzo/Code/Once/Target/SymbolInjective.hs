{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.Target.SymbolInjective where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Char
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.Char.Properties
import qualified MAlonzo.Code.Data.Digit
import qualified MAlonzo.Code.Data.Empty
import qualified MAlonzo.Code.Data.Fin.Base
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Properties
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.DivMod
import qualified MAlonzo.Code.Data.Nat.Show
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Induction.WellFounded
import qualified MAlonzo.Code.Once.Name.Chars
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Target.Symbol
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.Target.SymbolInjective.IsDigitC
d_IsDigitC_6 :: MAlonzo.Code.Agda.Builtin.Char.T_Char_6 -> ()
d_IsDigitC_6 = erased
-- Once.Target.SymbolInjective.NotDigitC
d_NotDigitC_10 :: MAlonzo.Code.Agda.Builtin.Char.T_Char_6 -> ()
d_NotDigitC_10 = erased
-- Once.Target.SymbolInjective.among-elim
d_among'45'elim_22 ::
  (MAlonzo.Code.Agda.Builtin.Char.T_Char_6 -> ()) ->
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_among'45'elim_22 ~v0 v1 v2 v3 ~v4 = du_among'45'elim_22 v1 v2 v3
du_among'45'elim_22 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 -> AgdaAny
du_among'45'elim_22 v0 v1 v2
  = case coe v1 of
      (:) v3 v4
        -> case coe v2 of
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v7 v8
               -> coe
                    du_at_50 (coe v0) (coe v4) (coe v7) (coe v8)
                    (coe
                       eqInt (coe MAlonzo.Code.Once.Name.Chars.d_toNat_6 v0)
                       (coe MAlonzo.Code.Once.Name.Chars.d_toNat_6 v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.SymbolInjective._.at
d_at_50 ::
  (MAlonzo.Code.Agda.Builtin.Char.T_Char_6 -> ()) ->
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  AgdaAny ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_at_50 ~v0 v1 ~v2 v3 v4 v5 ~v6 v7 ~v8 ~v9
  = du_at_50 v1 v3 v4 v5 v7
du_at_50 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  AgdaAny ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Bool -> AgdaAny
du_at_50 v0 v1 v2 v3 v4
  = if coe v4
      then coe v2
      else coe du_among'45'elim_22 (coe v0) (coe v1) (coe v3)
-- Once.Target.SymbolInjective.digit-elim
d_digit'45'elim_60 ::
  (MAlonzo.Code.Agda.Builtin.Char.T_Char_6 -> ()) ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_digit'45'elim_60 ~v0 v1 v2 = du_digit'45'elim_60 v1 v2
du_digit'45'elim_60 ::
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
du_digit'45'elim_60 v0 v1 v2
  = coe
      du_among'45'elim_22 (coe v1)
      (coe MAlonzo.Code.Once.Name.Chars.d_decDigits_16) (coe v0)
-- Once.Target.SymbolInjective.showDigit10-isDigit
d_showDigit10'45'isDigit_70 ::
  MAlonzo.Code.Data.Fin.Base.T_Fin_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_showDigit10'45'isDigit_70 = erased
-- Once.Target.SymbolInjective.unescape-aux
d_unescape'45'aux_74 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6
d_unescape'45'aux_74 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v1 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v8 v9
        -> if coe v8
             then coe seq (coe v9) (coe 'z')
             else coe
                    seq (coe v9)
                    (case coe v2 of
                       MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v10 v11
                         -> if coe v10
                              then coe seq (coe v11) (coe '\'')
                              else coe
                                     seq (coe v11)
                                     (case coe v3 of
                                        MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v12 v13
                                          -> if coe v12
                                               then coe seq (coe v13) (coe '+')
                                               else coe
                                                      seq (coe v13)
                                                      (case coe v4 of
                                                         MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v14 v15
                                                           -> if coe v14
                                                                then coe seq (coe v15) (coe '*')
                                                                else coe
                                                                       seq (coe v15)
                                                                       (case coe v5 of
                                                                          MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v16 v17
                                                                            -> if coe v16
                                                                                 then coe
                                                                                        seq
                                                                                        (coe v17)
                                                                                        (coe '!')
                                                                                 else coe
                                                                                        seq
                                                                                        (coe v17)
                                                                                        (case coe
                                                                                                v6 of
                                                                                           MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v18 v19
                                                                                             -> if coe
                                                                                                     v18
                                                                                                  then coe
                                                                                                         seq
                                                                                                         (coe
                                                                                                            v19)
                                                                                                         (coe
                                                                                                            '?')
                                                                                                  else coe
                                                                                                         seq
                                                                                                         (coe
                                                                                                            v19)
                                                                                                         (case coe
                                                                                                                 v7 of
                                                                                                            MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v20 v21
                                                                                                              -> if coe
                                                                                                                      v20
                                                                                                                   then coe
                                                                                                                          seq
                                                                                                                          (coe
                                                                                                                             v21)
                                                                                                                          (coe
                                                                                                                             '.')
                                                                                                                   else coe
                                                                                                                          seq
                                                                                                                          (coe
                                                                                                                             v21)
                                                                                                                          (coe
                                                                                                                             v0)
                                                                                                            _ -> MAlonzo.RTE.mazUnreachableError)
                                                                                           _ -> MAlonzo.RTE.mazUnreachableError)
                                                                          _ -> MAlonzo.RTE.mazUnreachableError)
                                                         _ -> MAlonzo.RTE.mazUnreachableError)
                                        _ -> MAlonzo.RTE.mazUnreachableError)
                       _ -> MAlonzo.RTE.mazUnreachableError)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.SymbolInjective.unescape
d_unescape_92 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6
d_unescape_92 v0
  = coe
      d_unescape'45'aux_74 (coe v0)
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0) (coe 'z'))
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0) (coe 'q'))
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0) (coe 'p'))
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0) (coe 't'))
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0) (coe 'b'))
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0) (coe 'h'))
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0) (coe 'd'))
-- Once.Target.SymbolInjective.TagEsc
d_TagEsc_96 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] -> ()
d_TagEsc_96 = erased
-- Once.Target.SymbolInjective.GenEsc
d_GenEsc_104 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] -> ()
d_GenEsc_104 = erased
-- Once.Target.SymbolInjective.OrdChar
d_OrdChar_110 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] -> ()
d_OrdChar_110 = erased
-- Once.Target.SymbolInjective.ZClass
d_ZClass_116 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] -> ()
d_ZClass_116 = erased
-- Once.Target.SymbolInjective.toList-showNat′
d_toList'45'showNat'8242'_124 ::
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_toList'45'showNat'8242'_124 = erased
-- Once.Target.SymbolInjective.zec-class-aux
d_zec'45'class'45'aux_146 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_zec'45'class'45'aux_146 ~v0 v1 v2 v3 v4 v5 v6 v7 v8
  = du_zec'45'class'45'aux_146 v1 v2 v3 v4 v5 v6 v7 v8
du_zec'45'class'45'aux_146 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_zec'45'class'45'aux_146 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v8 v9
        -> if coe v8
             then coe
                    seq (coe v9)
                    (coe
                       MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe 'z')
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased))))
             else coe
                    seq (coe v9)
                    (case coe v1 of
                       MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v10 v11
                         -> if coe v10
                              then coe
                                     seq (coe v11)
                                     (coe
                                        MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                        (coe
                                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe 'q')
                                           (coe
                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                              (coe
                                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                                 erased))))
                              else coe
                                     seq (coe v11)
                                     (case coe v2 of
                                        MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v12 v13
                                          -> if coe v12
                                               then coe
                                                      seq (coe v13)
                                                      (coe
                                                         MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                                         (coe
                                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                            (coe 'p')
                                                            (coe
                                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                               erased
                                                               (coe
                                                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                  erased erased))))
                                               else coe
                                                      seq (coe v13)
                                                      (case coe v3 of
                                                         MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v14 v15
                                                           -> if coe v14
                                                                then coe
                                                                       seq (coe v15)
                                                                       (coe
                                                                          MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                                                          (coe
                                                                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                             (coe 't')
                                                                             (coe
                                                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                erased
                                                                                (coe
                                                                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                   erased erased))))
                                                                else coe
                                                                       seq (coe v15)
                                                                       (case coe v4 of
                                                                          MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v16 v17
                                                                            -> if coe v16
                                                                                 then coe
                                                                                        seq
                                                                                        (coe v17)
                                                                                        (coe
                                                                                           MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                                                                           (coe
                                                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                              (coe
                                                                                                 'b')
                                                                                              (coe
                                                                                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                                 erased
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                                    erased
                                                                                                    erased))))
                                                                                 else coe
                                                                                        seq
                                                                                        (coe v17)
                                                                                        (case coe
                                                                                                v5 of
                                                                                           MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v18 v19
                                                                                             -> if coe
                                                                                                     v18
                                                                                                  then coe
                                                                                                         seq
                                                                                                         (coe
                                                                                                            v19)
                                                                                                         (coe
                                                                                                            MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                                                                                            (coe
                                                                                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                                               (coe
                                                                                                                  'h')
                                                                                                               (coe
                                                                                                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                                                  erased
                                                                                                                  (coe
                                                                                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                                                     erased
                                                                                                                     erased))))
                                                                                                  else coe
                                                                                                         seq
                                                                                                         (coe
                                                                                                            v19)
                                                                                                         (case coe
                                                                                                                 v6 of
                                                                                                            MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v20 v21
                                                                                                              -> if coe
                                                                                                                      v20
                                                                                                                   then coe
                                                                                                                          seq
                                                                                                                          (coe
                                                                                                                             v21)
                                                                                                                          (coe
                                                                                                                             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                                                                                                             (coe
                                                                                                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                                                                (coe
                                                                                                                                   'd')
                                                                                                                                (coe
                                                                                                                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                                                                   erased
                                                                                                                                   (coe
                                                                                                                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                                                                      erased
                                                                                                                                      erased))))
                                                                                                                   else coe
                                                                                                                          seq
                                                                                                                          (coe
                                                                                                                             v21)
                                                                                                                          (if coe
                                                                                                                                v7
                                                                                                                             then coe
                                                                                                                                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                                                                                                    (coe
                                                                                                                                       MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                                                                                                       (coe
                                                                                                                                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                                                                          erased
                                                                                                                                          erased))
                                                                                                                             else coe
                                                                                                                                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                                                                                                    (coe
                                                                                                                                       MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                                                                                                                       erased))
                                                                                                            _ -> MAlonzo.RTE.mazUnreachableError)
                                                                                           _ -> MAlonzo.RTE.mazUnreachableError)
                                                                          _ -> MAlonzo.RTE.mazUnreachableError)
                                                         _ -> MAlonzo.RTE.mazUnreachableError)
                                        _ -> MAlonzo.RTE.mazUnreachableError)
                       _ -> MAlonzo.RTE.mazUnreachableError)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.SymbolInjective.zec-class
d_zec'45'class_188 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_zec'45'class_188 v0
  = coe
      du_zec'45'class'45'aux_146
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0) (coe 'z'))
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0)
         (coe '\''))
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0) (coe '+'))
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0) (coe '*'))
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0) (coe '!'))
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0) (coe '?'))
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0) (coe '.'))
      (coe
         MAlonzo.Code.Once.Target.Symbol.d_symbol'45'char'63'_10 (coe v0))
-- Once.Target.SymbolInjective.zcsL
d_zcsL_192 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6]
d_zcsL_192
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246
      (coe MAlonzo.Code.Once.Target.Symbol.d_z'45'encode'45'char_40)
-- Once.Target.SymbolInjective.zencL
d_zencL_194 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6]
d_zencL_194
  = coe MAlonzo.Code.Once.Target.Symbol.d_z'45'encode'45'chars_50
-- Once.Target.SymbolInjective.head-class
d_head'45'class_200 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  Bool -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_head'45'class_200 v0 v1
  = if coe v1
      then coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
             (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 erased)
      else coe d_zec'45'class_188 (coe v0)
-- Once.Target.SymbolInjective.cons≢[]
d_cons'8802''91''93'_214 ::
  () ->
  AgdaAny ->
  [AgdaAny] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_cons'8802''91''93'_214 = erased
-- Once.Target.SymbolInjective.false≢true
d_false'8802'true_216 ::
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_false'8802'true_216 = erased
-- Once.Target.SymbolInjective.all-digits-mapped
d_all'45'digits'45'mapped_220 ::
  [MAlonzo.Code.Data.Fin.Base.T_Fin_10] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_all'45'digits'45'mapped_220 v0
  = case coe v0 of
      [] -> coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 erased
             (d_all'45'digits'45'mapped_220 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.SymbolInjective.charsInBase-all-digits
d_charsInBase'45'all'45'digits_228 ::
  Integer -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_charsInBase'45'all'45'digits_228 v0
  = coe
      d_all'45'digits'45'mapped_220
      (coe
         MAlonzo.Code.Data.List.Base.du_foldl_230
         (coe
            (\ v1 v2 ->
               coe
                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2) (coe v1)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
            (let v1 = 8 :: Integer in
             coe
               (let v2
                      = coe
                          MAlonzo.Code.Induction.WellFounded.du_wfRecBuilder_160
                          (coe
                             (\ v2 ->
                                let v3 = 8 :: Integer in
                                coe
                                  (\ v4 ->
                                     let v5
                                           = coe
                                               MAlonzo.Code.Data.Nat.Base.du__'47'__318 (coe v2)
                                               (coe (10 :: Integer)) in
                                     coe
                                       (let v6
                                              = coe
                                                  MAlonzo.Code.Data.Nat.DivMod.du__mod__1162
                                                  (coe v2) (coe (10 :: Integer)) in
                                        coe
                                          (case coe v5 of
                                             0 -> coe
                                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                    (coe
                                                       MAlonzo.Code.Data.List.Base.du_'91'_'93'_270
                                                       (coe v6))
                                                    erased
                                             _ -> let v7 = subInt (coe v5) (coe (1 :: Integer)) in
                                                  coe
                                                    (coe
                                                       MAlonzo.Code.Data.Digit.du_cons_106 (coe v6)
                                                       (coe
                                                          v4 v5
                                                          (coe
                                                             MAlonzo.Code.Data.Digit.du_lem_144
                                                             (coe v7) (coe v3)
                                                             (coe
                                                                MAlonzo.Code.Data.Fin.Base.du_toℕ_18
                                                                (coe v6)))))))))) in
                coe
                  (let v3 = quotInt (coe v0) (coe (10 :: Integer)) in
                   coe
                     (let v4
                            = coe
                                MAlonzo.Code.Data.Nat.DivMod.du__mod__1162 (coe v0)
                                (coe (10 :: Integer)) in
                      coe
                        (case coe v3 of
                           0 -> coe
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                  (coe MAlonzo.Code.Data.List.Base.du_'91'_'93'_270 (coe v4)) erased
                           _ -> let v5 = subInt (coe v3) (coe (1 :: Integer)) in
                                coe
                                  (coe
                                     MAlonzo.Code.Data.Digit.du_cons_106 (coe v4)
                                     (coe
                                        v2 v3
                                        (coe
                                           MAlonzo.Code.Data.Digit.du_lem_144 (coe v5) (coe v1)
                                           (coe
                                              MAlonzo.Code.Data.Fin.Base.du_toℕ_18
                                              (coe v4))))))))))))
-- Once.Target.SymbolInjective.HeadNotDigit
d_HeadNotDigit_232 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] -> ()
d_HeadNotDigit_232 = erased
-- Once.Target.SymbolInjective.digit-prefix-unique
d_digit'45'prefix'45'unique_244 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_digit'45'prefix'45'unique_244 v0 v1 ~v2 ~v3 v4 v5 ~v6 ~v7 v8
  = du_digit'45'prefix'45'unique_244 v0 v1 v4 v5 v8
du_digit'45'prefix'45'unique_244 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_digit'45'prefix'45'unique_244 v0 v1 v2 v3 v4
  = case coe v0 of
      []
        -> case coe v1 of
             []
               -> coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased (coe v4)
             (:) v5 v6
               -> coe
                    seq (coe v3) (coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12)
             _ -> MAlonzo.RTE.mazUnreachableError
      (:) v5 v6
        -> case coe v1 of
             []
               -> coe
                    seq (coe v2) (coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12)
             (:) v7 v8
               -> case coe v2 of
                    MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v11 v12
                      -> case coe v3 of
                           MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v15 v16
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                     (coe
                                        du_digit'45'prefix'45'unique_244 (coe v6) (coe v8) (coe v12)
                                        (coe v16) erased))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.SymbolInjective.len-prefix-cancel
d_len'45'prefix'45'cancel_318 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_len'45'prefix'45'cancel_318 v0 v1 ~v2 ~v3 ~v4 v5
  = du_len'45'prefix'45'cancel_318 v0 v1 v5
du_len'45'prefix'45'cancel_318 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_len'45'prefix'45'cancel_318 v0 v1 v2
  = case coe v0 of
      []
        -> coe
             seq (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased (coe v2))
      (:) v3 v4
        -> case coe v1 of
             (:) v5 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe du_len'45'prefix'45'cancel_318 (coe v4) (coe v6) erased))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.SymbolInjective._.cong-pred
d_cong'45'pred_350 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cong'45'pred_350 = erased
-- Once.Target.SymbolInjective.zenc++-nonempty
d_zenc'43''43''45'nonempty_366 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_zenc'43''43''45'nonempty_366 = erased
-- Once.Target.SymbolInjective.gen-split
d_gen'45'split_390 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_gen'45'split_390 ~v0 ~v1 ~v2 ~v3 ~v4 = du_gen'45'split_390
du_gen'45'split_390 :: MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_gen'45'split_390
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe MAlonzo.Code.Data.List.Properties.du_'8759''45'injective_48))
-- Once.Target.SymbolInjective.consStep
d_consStep_420 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consStep_420 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 ~v8
  = du_consStep_420 v6 v7
du_consStep_420 ::
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consStep_420 v0 v1
  = case coe v0 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> case coe v4 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
                      -> coe
                           seq (coe v6)
                           (case coe v1 of
                              MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v7
                                -> case coe v7 of
                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                                       -> case coe v9 of
                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                                              -> coe
                                                   seq (coe v11)
                                                   (coe
                                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                      erased
                                                      (coe
                                                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                         (coe
                                                            MAlonzo.Code.Data.List.Properties.du_'8759''45'injective_48)))
                                            _ -> MAlonzo.RTE.mazUnreachableError
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v7
                                -> case coe v7 of
                                     MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v8
                                       -> coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12
                                     MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v8
                                       -> coe
                                            seq (coe v8)
                                            (coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12)
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              _ -> MAlonzo.RTE.mazUnreachableError)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v2
        -> case coe v2 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v3
               -> case coe v1 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4
                      -> case coe v4 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
                             -> case coe v6 of
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
                                    -> coe
                                         seq (coe v8)
                                         (coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
                      -> case coe v4 of
                           MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v5
                             -> coe du_gen'45'split_390
                           MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v5
                             -> coe
                                  seq (coe v5) (coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v3
               -> coe
                    seq (coe v3)
                    (case coe v1 of
                       MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4
                         -> case coe v4 of
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
                                -> coe
                                     seq (coe v6) (coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12)
                              _ -> MAlonzo.RTE.mazUnreachableError
                       MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
                         -> case coe v4 of
                              MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v5
                                -> coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12
                              MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v5
                                -> coe
                                     seq (coe v5)
                                     (coe
                                        MAlonzo.Code.Data.List.Properties.du_'8759''45'injective_48)
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> MAlonzo.RTE.mazUnreachableError)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.SymbolInjective.zcsL-inj
d_zcsL'45'inj_516 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_zcsL'45'inj_516 = erased
-- Once.Target.SymbolInjective.zencL-inj
d_zencL'45'inj_550 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_zencL'45'inj_550 = erased
-- Once.Target.SymbolInjective.ValidIdentChars
d_ValidIdentChars_580 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] -> ()
d_ValidIdentChars_580 = erased
-- Once.Target.SymbolInjective.OpNameChars
d_OpNameChars_588 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] -> ()
d_OpNameChars_588 = erased
-- Once.Target.SymbolInjective.NameChars
d_NameChars_596 :: [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] -> ()
d_NameChars_596 = erased
-- Once.Target.SymbolInjective.mangL
d_mangL_600 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6]
d_mangL_600 v0
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         MAlonzo.Code.Data.Nat.Show.du_charsInBase_64 (coe (10 :: Integer))
         (coe
            MAlonzo.Code.Data.List.Base.du_length_268 (coe d_zencL_194 v0)))
      (coe d_zencL_194 v0)
-- Once.Target.SymbolInjective.headND
d_headND_610 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] -> AgdaAny
d_headND_610 v0 v1 ~v2 ~v3 = du_headND_610 v0 v1
du_headND_610 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 -> Bool -> AgdaAny
du_headND_610 v0 v1
  = if coe v1
      then erased
      else coe du_at_628 erased (coe d_zec'45'class_188 (coe v0))
-- Once.Target.SymbolInjective._.at
d_at_628 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> AgdaAny
d_at_628 ~v0 v1 ~v2 ~v3 v4 = du_at_628 v1 v4
du_at_628 ::
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> AgdaAny
du_at_628 v0 v1
  = case coe v1 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v2 -> erased
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v2
        -> case coe v2 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v3 -> erased
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v3
               -> coe seq (coe v3) (coe v0)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.SymbolInjective.zencL-headND
d_zencL'45'headND_636 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] -> AgdaAny -> AgdaAny
d_zencL'45'headND_636 v0 ~v1 v2 = du_zencL'45'headND_636 v0 v2
du_zencL'45'headND_636 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] -> AgdaAny -> AgdaAny
du_zencL'45'headND_636 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             du_headND_610 (coe v2)
             (coe MAlonzo.Code.Once.Name.Chars.d_isDecDigit_18 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.SymbolInjective.mangL-nonempty
d_mangL'45'nonempty_650 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_mangL'45'nonempty_650 = erased
-- Once.Target.SymbolInjective.joinUsL'
d_joinUsL''_658 ::
  [[MAlonzo.Code.Agda.Builtin.Char.T_Char_6]] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6]
d_joinUsL''_658 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v1)
             (coe d_withSep_660 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.SymbolInjective.withSep
d_withSep_660 ::
  [[MAlonzo.Code.Agda.Builtin.Char.T_Char_6]] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6]
d_withSep_660 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe '_')
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v1)
                (coe d_withSep_660 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.SymbolInjective.withSep-headND
d_withSep'45'headND_672 ::
  [[MAlonzo.Code.Agda.Builtin.Char.T_Char_6]] -> AgdaAny
d_withSep'45'headND_672 v0
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      (:) v1 v2 -> erased
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.SymbolInjective.peel
d_peel_686 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_peel_686 v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_peel_686 v0 v1
du_peel_686 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_peel_686 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            du_len'45'prefix'45'cancel_318 (coe d_zencL_194 v0)
            (coe d_zencL_194 v1) erased))
-- Once.Target.SymbolInjective.withSep-inj
d_withSep'45'inj_718 ::
  [[MAlonzo.Code.Agda.Builtin.Char.T_Char_6]] ->
  [[MAlonzo.Code.Agda.Builtin.Char.T_Char_6]] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_withSep'45'inj_718 = erased
-- Once.Target.SymbolInjective.joinL-inj
d_joinL'45'inj_752 ::
  [[MAlonzo.Code.Agda.Builtin.Char.T_Char_6]] ->
  [[MAlonzo.Code.Agda.Builtin.Char.T_Char_6]] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_joinL'45'inj_752 = erased
-- Once.Target.SymbolInjective.ValidName
d_ValidName_782 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 -> ()
d_ValidName_782 = erased
-- Once.Target.SymbolInjective.toList-showNat
d_toList'45'showNat_788 ::
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_toList'45'showNat_788 = erased
-- Once.Target.SymbolInjective.toList-zencode
d_toList'45'zencode_794 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_toList'45'zencode_794 = erased
-- Once.Target.SymbolInjective.toList-mangle
d_toList'45'mangle_800 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_toList'45'mangle_800 = erased
-- Once.Target.SymbolInjective._.L
d_L_808 :: MAlonzo.Code.Agda.Builtin.String.T_String_6 -> Integer
d_L_808 v0
  = coe
      MAlonzo.Code.Data.List.Base.du_length_268
      (coe
         MAlonzo.Code.Agda.Builtin.String.d_primStringToList_12
         (MAlonzo.Code.Once.Target.Symbol.d_z'45'encode_56 (coe v0)))
-- Once.Target.SymbolInjective.toList-joinUs
d_toList'45'joinUs_812 ::
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_toList'45'joinUs_812 = erased
-- Once.Target.SymbolInjective.body-rel
d_body'45'rel_832 ::
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_body'45'rel_832 = erased
-- Once.Target.SymbolInjective.once-symbol-path-injective
d_once'45'symbol'45'path'45'injective_840 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_once'45'symbol'45'path'45'injective_840 = erased
-- Once.Target.SymbolInjective._.M
d_M_852 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_M_852 ~v0 ~v1 ~v2 v3 = du_M_852 v3
du_M_852 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_M_852 v0
  = coe
      MAlonzo.Code.Once.Target.Symbol.d_join'45'us_64
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe MAlonzo.Code.Once.Target.Symbol.d_mangle'45'component_60)
         (coe MAlonzo.Code.Once.Spec.Name.d_parts_10 (coe v0)))
-- Once.Target.SymbolInjective._.teq
d_teq_856 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_teq_856 = erased
-- Once.Target.SymbolInjective._.bodyEq
d_bodyEq_858 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bodyEq_858 = erased
-- Once.Target.SymbolInjective.once-symbol-own-injective
d_once'45'symbol'45'own'45'injective_868 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_once'45'symbol'45'own'45'injective_868 = erased
-- Once.Target.SymbolInjective.once-symbol-own-≢
d_once'45'symbol'45'own'45''8802'_880 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_once'45'symbol'45'own'45''8802'_880 = erased
